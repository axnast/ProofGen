import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJCompLemma4
import ProofGen.Conjecture199.Conjecture199BJCompLemma4_6
import ProofGen.Conjecture199.Conjecture199BJCompLemma6
import ProofGen.Conjecture199.Conjecture199BJCompLemma5
import ProofGen.Conjecture199.Conjecture199BJCompIndep
import ProofGen.Conjecture199.Conjecture199BJCompCycleKit
import ProofGen.Conjecture199.Conjecture199BJCompSegments
import ProofGen.Conjecture199.Conjecture199BJArcLemma2
import ProofGen.Conjecture199.Conjecture199BJCompRegime
import ProofGen.Conjecture199.Conjecture199BJS0S8

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Lemma 10 (Module #54)

Component-level, arc-faithful formalization of Bigalke–Jung (1979) Lemma 10.

For a longest cycle `cyc : Fin L → V`, a connected off-cycle component `H`,
consecutive attachment pairs `a,b` (first segment `L_1 = C[u_a,w_b]`) and
`c,c'` (a later segment `L_j = C[u_c,w_{c'}]`, `c ≠ a`), with
`u_a = cyc (cSucc a)`, `u_c = cyc (cSucc c)`, `p_a = cyc (cSucc (cSucc a))`,
if `u_a` is joined by arcs to two distinct vertices `cyc y`, `cyc y'` in
`C(v_j,v_{j+1}]` and `AlphaLe G (|AttSet| + 1)`, then:

* `cyc y` and `cyc y'` are adjacent on `C` (they are consecutive cycle indices);
* there is no arc from `p_a` to any successor `u_l` with `l ≠ a`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.emptyLine false
set_option linter.style.whitespace false
set_option linter.style.openClassical false
set_option linter.style.setOption false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma10

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompLemma1
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompLemma3
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma4_6
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Cyclic-position helpers -/

/-- Advancing by `n` steps increases the position relative to `base` by `n`,
as long as the resulting position is still below `L`. -/
lemma pos_next_iter_of_add {L : ℕ} (base t : Fin L) {n : ℕ}
    (hn : pos base t + n < L) :
    pos base ((next^[n]) t) = pos base t + n := by
  have ht : (next^[fdist base t]) base = t := next_iter_fdist base t
  have hiter : (next^[n]) t = (next^[fdist base t + n]) base := by
    calc (next^[n]) t = (next^[n]) ((next^[fdist base t]) base) := by
          conv_lhs => rw [← ht]
      _ = (next^[n + fdist base t]) base :=
        (Function.iterate_add_apply next n (fdist base t) base).symm
      _ = (next^[fdist base t + n]) base := by rw [Nat.add_comm]
  show fdist base ((next^[n]) t) = fdist base t + n
  rw [hiter]
  exact fdist_next_iter base (by simpa [pos] using hn)

/-- Additivity of cyclic positions when the intermediate sum stays below `L`. -/
lemma pos_add_of_sum_lt {L : ℕ} {base c y : Fin L}
    (h : pos base c + pos c y < L) :
    pos base y = pos base c + pos c y := by
  have hiter : (next^[pos c y]) c = y := by
    simpa [pos] using next_iter_fdist c y
  calc pos base y = pos base ((next^[pos c y]) c) := by rw [hiter]
    _ = pos base c + pos c y := pos_next_iter_of_add base c h

/-- Position of the successor when it does not wrap to the base. -/
lemma pos_succ_of_att_next {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {c c' l : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcnext : IsNextAtt G cyc H c c')
    (hl : AttIdx G cyc H l) :
    (l = c ∧ pos c (cSucc l) = 1) ∨
      (l ≠ c ∧ fdist c c' + 1 ≤ pos c (cSucc l) ∧ pos c (cSucc l) < L) := by
  by_cases hlc : l = c
  · subst l
    left
    exact ⟨rfl, pos_cSucc_self hmax.1.1 c⟩
  · right
    refine ⟨hlc, ?_, pos_lt c (cSucc l)⟩
    have h := pos_cSucc_ge_of_att_ne hmax hconn hdisj hcnext hl hlc
    simpa [pos] using h

/-- A vertex at position `≥ 2` and `< fdist c c'` in the segment `c,c'` is not
an attachment index, is not in `USucc`, and is not in `WPred`. -/
lemma seg_inner_not_att_not_U {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {c c' t : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcnext : IsNextAtt G cyc H c c')
    (ht2 : 2 ≤ pos c t) (htd : pos c t < fdist c c') :
    ¬ AttIdx G cyc H t ∧ cyc t ∉ USucc G cyc H := by
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hposd : pos c c' = fdist c c' := rfl
  have hOn : OnOpen c c' t := by
    unfold OnOpen
    have h0 : 0 < fdist c t := by simpa [pos] using (by omega : 0 < pos c t)
    have hlt : fdist c t < fdist c c' := by simpa [pos] using htd
    exact ⟨h0, hlt⟩
  have hnotatt : ¬ AttIdx G cyc H t := hcnext.not_att_of_onOpen hOn
  refine ⟨hnotatt, ?_⟩
  intro hmem
  rw [mem_USucc] at hmem
  obtain ⟨l, hl, heq⟩ := hmem
  have hidx : cSucc l = t := hcyc heq
  rcases pos_succ_of_att_next hmax hconn hdisj hcnext hl with ⟨hlc, hp1⟩ | ⟨hlc, hge, _⟩
  · have h := congrArg (pos c) hidx
    omega
  · have h := congrArg (pos c) hidx
    omega

/-- No attachment successor `cSucc l` has index position in `[2, fdist c c']`
relative to the segment start `c` when `c'` is the next attachment after `c`. -/
lemma not_USucc_index_of_pos_between {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {c c' t l : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcnext : IsNextAtt G cyc H c c')
    (hl : AttIdx G cyc H l)
    (ht2 : 2 ≤ pos c t) (htd : pos c t ≤ fdist c c') :
    cSucc l ≠ t := by
  intro heq
  have hp := congrArg (pos c) heq
  rcases pos_succ_of_att_next hmax hconn hdisj hcnext hl with ⟨rfl, hp1⟩ | ⟨_, hge, _⟩
  · omega
  · omega

/-- Forward endpoint bound step: if two arcs start at consecutive cycle
vertices `i1, i2 = i1⁺` and the endpoint at `i1` lies in
`C(v_{j+1}, u_1]`, then any endpoint at `i2` also lies in that interval. -/
lemma forward_step_bound {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {c c' a i1 i2 l1 l2 : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcnext : IsNextAtt G cyc H c c')
    (hi2 : i2 = cSucc i1)
    (hi1_pos : 2 ≤ pos c i1) (hi12 : pos c i1 < pos c i2)
    (hi2_le : pos c i2 ≤ fdist c c')
    (hl1 : AttIdx G cyc H l1) (hl2 : AttIdx G cyc H l2)
    (hbound : fdist c c' < pos c (cSucc l1) ∧
      pos c (cSucc l1) ≤ pos c (cSucc a))
    (B1 : Arc G cyc H (cyc i1) (cyc (cSucc l1)))
    (B2 : Arc G cyc H (cyc i2) (cyc (cSucc l2))) :
    fdist c c' < pos c (cSucc l2) ∧
      pos c (cSucc l2) ≤ pos c (cSucc a) := by
  have hL : 3 ≤ L := hmax.1.1
  have hdlt : fdist c c' < L := fdist_lt c c'
  by_cases heq : l1 = l2
  · subst l2
    exact hbound
  · have hj12 : cSucc l1 ≠ cSucc l2 := fun h => heq (cSucc_injective h)
    have hi1_u : cSucc l1 ≠ i1 :=
      not_USucc_index_of_pos_between hmax hconn hdisj hcnext hl1 hi1_pos
        (le_trans (le_of_lt hi12) hi2_le)
    have hi2_u : cSucc l1 ≠ i2 := by
      apply not_USucc_index_of_pos_between hmax hconn hdisj hcnext hl1
      · omega
      · exact hi2_le
    have hj2i1 : cSucc l2 ≠ i1 :=
      not_USucc_index_of_pos_between hmax hconn hdisj hcnext hl2 hi1_pos
        (le_trans (le_of_lt hi12) hi2_le)
    have hj2i2 : cSucc l2 ≠ i2 :=
      not_USucc_index_of_pos_between hmax hconn hdisj hcnext hl2 (by omega) hi2_le
    have hUU : OnOpen i2 (cSucc l1) (cSucc l2) :=
      lemma2_UU hmax hconn hdisj hi2 ⟨l1, hl1, rfl⟩ ⟨l2, hl2, rfl⟩
        hi1_u hi2_u hj2i1 hj2i2 hj12 B1 B2
    have hp_i2_lt : pos c i2 < pos c (cSucc l1) := by
      have := hbound.1
      have := hi2_le
      omega
    have hpj1_ltL : pos c (cSucc l1) < L := pos_lt c (cSucc l1)
    have hbetween := pos_between_of_onOpen_pos_lt hp_i2_lt hpj1_ltL hUU
    have hp_j2_gt : 2 ≤ pos c (cSucc l2) := by
      have h1 := hbetween.1
      omega
    have hp_j2_lt : pos c (cSucc l2) < pos c (cSucc l1) := hbetween.2
    rcases pos_succ_of_att_next hmax hconn hdisj hcnext hl2 with ⟨rfl, hp1⟩ | ⟨_, hge, _⟩
    · omega
    · exact ⟨by omega, by omega⟩

/-- Backward endpoint bound step: if two arcs start at consecutive cycle
vertices `i1, i2 = i1⁺` and the endpoint at `i2` lies in `C[u_1, u_j]`, then
the endpoint at `i1` also lies in that interval. -/
lemma backward_step_bound {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {c c' a i1 i2 l1 l2 : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcnext : IsNextAtt G cyc H c c')
    (hi2 : i2 = cSucc i1)
    (hq : fdist c c' < pos c (cSucc a))
    (hi1_pos : 2 ≤ pos c i1) (hi12 : pos c i1 < pos c i2)
    (hi2_le : pos c i2 ≤ fdist c c')
    (hl1 : AttIdx G cyc H l1) (hl2 : AttIdx G cyc H l2)
    (hbound2 : l2 = c ∨ pos c (cSucc a) ≤ pos c (cSucc l2))
    (B1 : Arc G cyc H (cyc i1) (cyc (cSucc l1)))
    (B2 : Arc G cyc H (cyc i2) (cyc (cSucc l2))) :
    l1 = c ∨ pos c (cSucc a) ≤ pos c (cSucc l1) := by
  have hdlt : fdist c c' < L := fdist_lt c c'
  by_cases heq : l1 = l2
  · subst l2
    exact hbound2
  · have hj12 : cSucc l1 ≠ cSucc l2 := fun h => heq (cSucc_injective h)
    have hi1_le : pos c i1 ≤ fdist c c' := le_trans (le_of_lt hi12) hi2_le
    have hj1i1 : cSucc l1 ≠ i1 :=
      not_USucc_index_of_pos_between hmax hconn hdisj hcnext hl1 hi1_pos hi1_le
    have hj1i2 : cSucc l1 ≠ i2 :=
      not_USucc_index_of_pos_between hmax hconn hdisj hcnext hl1 (by omega) hi2_le
    have hj2i1 : cSucc l2 ≠ i1 :=
      not_USucc_index_of_pos_between hmax hconn hdisj hcnext hl2 hi1_pos hi1_le
    have hj2i2 : cSucc l2 ≠ i2 :=
      not_USucc_index_of_pos_between hmax hconn hdisj hcnext hl2 (by omega) hi2_le
    have hUU : OnOpen i2 (cSucc l1) (cSucc l2) :=
      lemma2_UU hmax hconn hdisj hi2 ⟨l1, hl1, rfl⟩ ⟨l2, hl2, rfl⟩
        hj1i1 hj1i2 hj2i1 hj2i2 hj12 B1 B2
    by_cases hl1c : l1 = c
    · exact Or.inl hl1c
    · right
      have hpos_j1_ge : fdist c c' + 1 ≤ pos c (cSucc l1) := by
        rcases pos_succ_of_att_next hmax hconn hdisj hcnext hl1 with ⟨h, _⟩ | ⟨_, hge, _⟩
        · exact absurd h hl1c
        · exact hge
      have hp_i2_lt_j1 : pos c i2 < pos c (cSucc l1) := by omega
      have hfd_sub : fdist i2 (cSucc l1) = pos c (cSucc l1) - pos c i2 :=
        fdist_eq_sub_of_pos_le c i2 (cSucc l1) (le_of_lt hp_i2_lt_j1)
      have hon : OnOpen i2 (cSucc l1) (cSucc l2) := hUU
      unfold OnOpen at hon
      rw [hfd_sub] at hon
      have hlt12 := hon.2
      rcases hbound2 with hl2c | hpos_j2_ge
      · subst l2
        have hp_j2 : pos c (cSucc c) = 1 := pos_cSucc_self hmax.1.1 c
        have hfd_j2 : fdist i2 (cSucc c) = L - pos c i2 + 1 := by
          have hpos1 : pos c i2 < L := pos_lt c i2
          have hcwrap : pos c (cSucc c) < pos c i2 := by
            rw [hp_j2]
            omega
          have h := fdist_eq_wrap_of_pos_gt c i2 (cSucc c) hcwrap
          rw [hp_j2] at h
          omega
        rw [hfd_j2] at hlt12
        have hj1le : pos c (cSucc l1) ≤ L - 1 := by
          have := pos_lt c (cSucc l1)
          omega
        omega
      · have hp_j2_pos_gt_i2 : pos c i2 < pos c (cSucc l2) := by omega
        have hfd_j2 : fdist i2 (cSucc l2) = pos c (cSucc l2) - pos c i2 :=
          fdist_eq_sub_of_pos_le c i2 (cSucc l2) (le_of_lt hp_j2_pos_gt_i2)
        rw [hfd_j2] at hlt12
        omega

/-- **Forward endpoint constraint.** If `B` is an arc from `u_a` to `cyc y`
inside the segment `c,c'`, and `t` is at or after `y` (but still in the closed
segment `[c,c']`), then every arc from `cyc t` to a successor `u_l` of an
attachment ends on `C[v_{j+1}, u_a]`, i.e. strictly after `c'` and at or before
`u_a`. -/
lemma arc_U_forward_bound {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y t l : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hyd : pos c y ≤ fdist c c')
    (hl : AttIdx G cyc H l)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (hyt : pos c y < pos c t) (htd : pos c t ≤ fdist c c')
    (A : Arc G cyc H (cyc t) (cyc (cSucc l))) :
    fdist c c' < pos c (cSucc l) ∧
      pos c (cSucc l) ≤ pos c (cSucc a) := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hq : fdist c c' < pos c (cSucc a) := by
    have h := pos_cSucc_ge_of_att_ne hmax hconn hdisj hcnext hnext.att_a (Ne.symm hca)
    omega
  have hLa : AttIdx G cyc H a := hnext.att_a
  have hdh := att_fdist_bounds hmax hconn hdisj hcnext.att_a hcnext.att_b hcnext.ne
  have hdL2 : fdist c c' ≤ L - 2 := hdh.2
  have aux : ∀ n : ℕ, ∀ (t l : Fin L), AttIdx G cyc H l →
      pos c t = pos c y + (n + 1) → pos c t ≤ fdist c c' →
      ∀ A : Arc G cyc H (cyc t) (cyc (cSucc l)),
        fdist c c' < pos c (cSucc l) ∧
          pos c (cSucc l) ≤ pos c (cSucc a) := by
    intro n
    induction n with
    | zero =>
        intro t l hl' htpos htle A
        have hpy1 : pos c y + 1 < L := by omega
        have hsucc_pos : pos c (cSucc y) = pos c y + 1 :=
          pos_cSucc_of_lt hL hpy1
        have ht_eq : t = cSucc y := by
          apply pos_injective c
          rw [htpos, hsucc_pos]
        subst t
        have hi12 : pos c y < pos c (cSucc y) := by omega
        have hi2_le : pos c (cSucc y) ≤ fdist c c' := htle
        have hbound1 : fdist c c' < pos c (cSucc a) ∧
            pos c (cSucc a) ≤ pos c (cSucc a) := ⟨hq, le_refl _⟩
        exact forward_step_bound hmax hconn hdisj hcnext rfl hy2 hi12 hi2_le
          hLa hl' hbound1 B.symm A
    | succ n ih =>
        intro t l hl' htpos htle A
        let pred : Fin L := cPred t
        have hpred_ne : c ≠ t := by
          intro hct
          have h0 : pos c t = 0 := by rw [hct, pos_self]
          omega
        have hsucc_pred : t = cSucc pred := by
          dsimp [pred]
          exact (cSucc_cPred t).symm
        have hpred_pos : pos c pred = pos c t - 1 := by
          dsimp [pred]
          have h := pos_cPred_of_ne (base := c) (a := t) hpred_ne
          simpa [pos] using h
        have hpred_pos_eq : pos c pred = pos c y + (n + 1) := by omega
        have hpred_le : pos c pred < fdist c c' := by omega
        have hpred_ge2 : 2 ≤ pos c pred := by omega
        have hnot := seg_inner_not_att_not_U hmax hconn hdisj hcnext hpred_ge2 hpred_le
        obtain ⟨h0, hhH, _⟩ := hnext.att_a
        obtain ⟨lp, hlp, hadj⟩ :=
          exists_USucc_adj_of_cycle_not_att hmax hconn hdisj halpha hhH
            hnot.1 hnot.2
        let P : Arc G cyc H (cyc pred) (cyc (cSucc lp)) := Arc.of_adj hadj
        have hboundp := ih pred lp hlp hpred_pos_eq (le_of_lt hpred_le) P
        have hpred_to_t : pos c pred < pos c t := by omega
        exact forward_step_bound hmax hconn hdisj hcnext hsucc_pred hpred_ge2 hpred_to_t
          htle hlp hl' hboundp P A
  let n : ℕ := pos c t - pos c y - 1
  have htpos : pos c t = pos c y + (n + 1) := by
    dsimp [n]
    omega
  exact aux n t l hl htpos htd A

/-- **Backward endpoint constraint.** If `B'` is an arc from `u_a` to `cyc y'`
inside the segment `c,c'`, and `t` is at or before `y'` (but at or after `y`),
then every arc from `cyc t` to a successor `u_l` ends on `C[u_a, u_c]`, i.e.
either at `u_c` (`l = c`) or at or after `u_a`. -/
lemma arc_U_backward_bound {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' t l : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hy'_le : pos c y' ≤ fdist c c')
    (hl : AttIdx G cyc H l)
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y'))
    (hyt : pos c y ≤ pos c t) (hty' : pos c t < pos c y')
    (A : Arc G cyc H (cyc t) (cyc (cSucc l))) :
    l = c ∨ pos c (cSucc a) ≤ pos c (cSucc l) := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hq : fdist c c' < pos c (cSucc a) := by
    have h := pos_cSucc_ge_of_att_ne hmax hconn hdisj hcnext hnext.att_a (Ne.symm hca)
    omega
  have hLa : AttIdx G cyc H a := hnext.att_a
  have aux : ∀ n : ℕ, ∀ (t l : Fin L), AttIdx G cyc H l →
      pos c t = pos c y' - (n + 1) → pos c y ≤ pos c t →
      pos c t < pos c y' →
      ∀ A : Arc G cyc H (cyc t) (cyc (cSucc l)),
        l = c ∨ pos c (cSucc a) ≤ pos c (cSucc l) := by
    intro n
    induction n with
    | zero =>
        intro t l hl' htpos hty hlt A
        have hty'_pos : pos c y' < L := pos_lt c y'
        have ht_lt_L : pos c t < L := pos_lt c t
        have hpred_ne : c ≠ y' := by
          intro hcy'
          have h0 : pos c y' = 0 := by rw [hcy', pos_self]
          omega
        have hpred_pos : pos c (cPred y') = pos c y' - 1 := by
          have h := pos_cPred_of_ne (base := c) (a := y') hpred_ne
          simpa [pos] using h
        have ht_eq : t = cPred y' := by
          apply pos_injective c
          rw [htpos, hpred_pos]
        subst t
        have hsucc : y' = cSucc (cPred y') := (cSucc_cPred y').symm
        have hi1_pos : 2 ≤ pos c (cPred y') := by
          rw [hpred_pos]; omega
        have hi12 : pos c (cPred y') < pos c y' := by rw [hpred_pos]; omega
        have hi2_le : pos c y' ≤ fdist c c' := hy'_le
        have hbound2 : a = c ∨ pos c (cSucc a) ≤ pos c (cSucc a) :=
          Or.inr (le_refl _)
        exact backward_step_bound hmax hconn hdisj hcnext hsucc hq hi1_pos hi12
          hi2_le hl' hLa hbound2 A B'.symm
    | succ n ih =>
        intro t l hl' htpos hty hlt A
        let z : Fin L := cSucc t
        have hz_pos_lt : pos c t + 1 < L := by
          have := pos_lt c y'; omega
        have hz_pos : pos c z = pos c t + 1 := by
          dsimp [z]
          exact pos_cSucc_of_lt hL hz_pos_lt
        have hz_eq : pos c z = pos c y' - (n + 1) := by omega
        have hz_ge_y : pos c y ≤ pos c z := by omega
        have hz_lt_y' : pos c z < pos c y' := by omega
        have hz_le_d : pos c z < fdist c c' := by omega
        have hz_ge2 : 2 ≤ pos c z := by omega
        have hnot := seg_inner_not_att_not_U hmax hconn hdisj hcnext hz_ge2 hz_le_d
        obtain ⟨h0, hhH, _⟩ := hnext.att_a
        obtain ⟨lp, hlp, hadj⟩ :=
          exists_USucc_adj_of_cycle_not_att hmax hconn hdisj halpha hhH
            hnot.1 hnot.2
        let P : Arc G cyc H (cyc z) (cyc (cSucc lp)) := Arc.of_adj hadj
        have hbound_p := ih z lp hlp hz_eq hz_ge_y hz_lt_y' P
        have hi1_pos : 2 ≤ pos c t := by omega
        have hi12 : pos c t < pos c z := by omega
        have hz_le_d' : pos c z ≤ fdist c c' := le_of_lt hz_le_d
        exact backward_step_bound hmax hconn hdisj hcnext rfl hq hi1_pos hi12 hz_le_d'
          hl' hlp hbound_p A P
  let n : ℕ := pos c y' - pos c t - 1
  have htpos : pos c t = pos c y' - (n + 1) := by
    dsimp [n]
    omega
  exact aux n t l hl htpos hyt hty' A

/-- If `t` is at position `1..fdist c c'` in the segment `c,c'`, then `t` either
is the first successor `cSucc c`, or the next attachment `c'`, or a strict
interior vertex. -/
lemma seg_index_cases {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {c c' t : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hcnext : IsNextAtt G cyc H c c')
    (ht1 : 1 ≤ pos c t) (htd : pos c t ≤ fdist c c') :
    t = cSucc c ∨ t = c' ∨ (2 ≤ pos c t ∧ pos c t < fdist c c') := by
  have hL : 3 ≤ L := hmax.1.1
  by_cases h1 : pos c t = 1
  · left
    apply pos_injective c
    rw [h1]
    exact (pos_cSucc_self hL c).symm
  · by_cases hd : pos c t = fdist c c'
    · right; left
      apply pos_injective c
      rw [hd]
      show fdist c c' = fdist c c'
      rfl
    · right; right
      omega

/-- At a strict interior vertex `t` between `y` and `y'`, any arc to a successor
`u_l` of an attachment must end at `u_a` (`l = a`). -/
lemma inner_arc_target_eq_a {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' t l : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hy'_le : pos c y' ≤ fdist c c')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y'))
    (hyt : pos c y < pos c t) (hty' : pos c t < pos c y')
    (htd : pos c t ≤ fdist c c')
    (hl : AttIdx G cyc H l)
    (A : Arc G cyc H (cyc t) (cyc (cSucc l))) :
    l = a := by
  have hL : 3 ≤ L := hmax.1.1
  have hd2 : 2 ≤ fdist c c' := hcnext.fdist_ge_two hmax hconn hdisj
  have hy_le : pos c y ≤ fdist c c' := by
    have := hty'.le
    omega
  have hyt_le : pos c y ≤ pos c t := le_of_lt hyt
  have hb1 := arc_U_forward_bound hmax hconn hdisj hnext hcnext hca halpha
    hy2 hy_le hl B hyt htd A
  have hb2 := arc_U_backward_bound hmax hconn hdisj hnext hcnext hca halpha
    hy2 hy'_le hl B' hyt_le hty' A
  have hpos_u1 : pos c (cSucc a) = pos c (cSucc a) := rfl
  rcases hb2 with hlc | hge
  · subst l
    have hpos_uc : pos c (cSucc c) = 1 := pos_cSucc_self hL c
    have := hb1.1
    have := hb1.2
    omega
  · have heq : pos c (cSucc l) = pos c (cSucc a) := le_antisymm hb1.2 hge
    have hidx : cSucc l = cSucc a := pos_injective c heq
    exact cSucc_injective hidx

/-- Every strict interior vertex between `y` and `y'` is adjacent to `u_a`. -/
lemma inner_arc_to_u_a {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' t : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hy'_le : pos c y' ≤ fdist c c')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y'))
    (hyt : pos c y < pos c t) (hty' : pos c t < pos c y') :
    Nonempty (Arc G cyc H (cyc t) (cyc (cSucc a))) := by
  classical
  have hdlt : fdist c c' < L := fdist_lt c c'
  have ht_lt_d : pos c t < fdist c c' := by omega
  have ht_ge2 : 2 ≤ pos c t := by omega
  have hnot := seg_inner_not_att_not_U hmax hconn hdisj hcnext ht_ge2 ht_lt_d
  obtain ⟨h, hhH, _⟩ := hnext.att_a
  obtain ⟨l, hl, hadj⟩ :=
    exists_USucc_adj_of_cycle_not_att hmax hconn hdisj halpha hhH hnot.1 hnot.2
  let A : Arc G cyc H (cyc t) (cyc (cSucc l)) := Arc.of_adj hadj
  have hla : l = a := inner_arc_target_eq_a hmax hconn hdisj hnext hcnext hca
    halpha hy2 hy'_le B B' hyt hty' (le_of_lt ht_lt_d) hl A
  subst l
  exact ⟨A⟩

/-- At a strict interior vertex between `y` and `y'`, the only successor
`u_l` adjacent to it is `u_a`. -/
lemma inner_adj_uSucc_eq_a {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' t l : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hy'_le : pos c y' ≤ fdist c c')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y'))
    (hyt : pos c y < pos c t) (hty' : pos c t < pos c y')
    (hl : AttIdx G cyc H l)
    (hadj : G.Adj (cyc t) (cyc (cSucc l))) :
    l = a :=
  inner_arc_target_eq_a hmax hconn hdisj hnext hcnext hca halpha hy2 hy'_le B B'
    hyt hty' (le_trans (le_of_lt hty') hy'_le) hl (Arc.of_adj hadj)

/-- In the ordered configuration, there is an arc from `u_a` to the successor
of `y` on `C`. -/
lemma exists_arc_u_a_to_succ {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hlt : pos c y < pos c y')
    (hy'_le : pos c y' ≤ fdist c c')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y')) :
    Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc (cSucc y))) := by
  have hL : 3 ≤ L := hmax.1.1
  have hdlt : fdist c c' < L := fdist_lt c c'
  have hysucc_pos : pos c (cSucc y) = pos c y + 1 := by
    apply pos_cSucc_of_lt hL
    omega
  by_cases hEqpos : pos c (cSucc y) = pos c y'
  · have hEq : cSucc y = y' := pos_injective c hEqpos
    exact ⟨by rw [hEq]; exact B'⟩
  · have hysucc_lt : pos c (cSucc y) < pos c y' := by omega
    have hysucc_gt : pos c y < pos c (cSucc y) := by omega
    obtain ⟨hA⟩ := inner_arc_to_u_a hmax hconn hdisj hnext hcnext hca halpha
      hy2 hy'_le B B' hysucc_gt hysucc_lt
    exact ⟨hA.symm⟩

/-- Two arcs with the same start and endpoints at consecutive cycle vertices
cannot share an interior vertex. -/
lemma false_of_arc_share_interior_same_start_consec {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {x : V} {i : Fin L} {z : V}
    (hmax : IsLongestCycle G L cyc)
    (A : Arc G cyc H x (cyc i)) (B : Arc G cyc H x (cyc (cSucc i)))
    (hzA : z ∈ A.p.support) (hzx : z ≠ x) (hzi : z ≠ cyc i)
    (hzB : z ∈ B.p.support) (hzy : z ≠ cyc (cSucc i)) : False := by
  have hzArev : z ∈ A.symm.p.support := by simpa [Arc.symm] using hzA
  have hzBrev : z ∈ B.symm.p.support := by simpa [Arc.symm] using hzB
  exact false_of_arc_share_interior_of_consec hmax A.symm B.symm
    hzArev hzi hzx hzBrev hzy hzx

/-- Tails of two arcs with the same start and consecutive cycle endpoints are
disjoint. -/
lemma arc_tail_disjoint_of_same_start_consec_ends {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {x : V} {i : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (A : Arc G cyc H x (cyc i)) (B : Arc G cyc H x (cyc (cSucc i))) :
    A.p.support.tail.Disjoint B.p.support.tail := by
  have hL : 3 ≤ L := hmax.1.1
  have hne : cyc i ≠ cyc (cSucc i) := by
    intro h
    exact cSucc_ne_self hL i (hmax.1.2.1 h).symm
  refine arc_tail_disjoint_of_no_share_interior A B ⟨i, rfl⟩ ⟨cSucc i, rfl⟩ hne ?_
  intro z hzA hzxA hzi hzB hzxB hzj
  exact false_of_arc_share_interior_same_start_consec hmax A B hzA hzxA hzi hzB hzj

/-- The reverse tail of one arc and the forward tail of a second arc with the
same start and consecutive cycle endpoints are disjoint. -/
lemma arc_reverse_tail_disjoint_same_start_consec_ends {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {x : V} {i : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (A : Arc G cyc H x (cyc i)) (B : Arc G cyc H x (cyc (cSucc i)))
    (hxC : Cmem cyc x) (hne : x ≠ cyc (cSucc i)) :
    A.p.reverse.support.tail.Disjoint B.p.support.tail := by
  refine arc_reverse_tail_disjoint_of_no_share_interior A B hxC
    ⟨i, rfl⟩ ⟨cSucc i, rfl⟩ hne ?_
  intro z hzA hzxA hzi hzB hzxB hzj
  exact false_of_arc_share_interior_same_start_consec hmax A B hzA hzxA hzi hzB hzj

lemma chain2_pairTail {G : SimpleGraph V} {a b c : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c)
    (h12 : w1.support.tail.Disjoint w2.support.tail) :
    (Chain.cons w1 (Chain.cons w2 (Chain.nil (G := G) c))).PairTail := by
  have h2 : ∀ t ∈ (Chain.nil (G := G) c).tails, w2.support.tail.Disjoint t := by
    intro t ht
    simp [Chain.tails] at ht
  have h1 : ∀ t ∈ (Chain.cons w2 (Chain.nil (G := G) c)).tails,
      w1.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h12
    · simp at ht
  exact ⟨⟨trivial, h2⟩, h1⟩

lemma chain3_pairTail {G : SimpleGraph V} {a b c d : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d)
    (h12 : w1.support.tail.Disjoint w2.support.tail)
    (h13 : w1.support.tail.Disjoint w3.support.tail)
    (h23 : w2.support.tail.Disjoint w3.support.tail) :
    (Chain.cons w1 (Chain.cons w2 (Chain.cons w3 (Chain.nil (G := G) d)))).PairTail := by
  have h3 : ∀ t ∈ (Chain.nil (G := G) d).tails, w3.support.tail.Disjoint t := by
    intro t ht
    simp [Chain.tails] at ht
  have h2 : ∀ t ∈ (Chain.cons w3 (Chain.nil (G := G) d)).tails,
      w2.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h23
    · simp at ht
  have h1 : ∀ t ∈ (Chain.cons w2 (Chain.cons w3 (Chain.nil (G := G) d))).tails,
      w1.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h12
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h13
    · simp at ht
  exact ⟨⟨⟨trivial, h3⟩, h2⟩, h1⟩

lemma not_mem_cycSegWalk_tail_pos_le {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {base u v t : Fin L} (hc : IsCycleEmb G L cyc)
    (huv : pos base u ≤ pos base v)
    (ht : ¬ (pos base u < pos base t ∧ pos base t ≤ pos base v)) :
    cyc t ∉ (cycSegWalk hc u v).support.tail := by
  rwa [mem_cycSegWalk_tail_pos_of_le hc huv]

lemma not_mem_cycSegWalk_tail_pos_gt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {base u v t : Fin L} (hc : IsCycleEmb G L cyc)
    (huv : pos base v < pos base u)
    (ht : ¬ (pos base u < pos base t ∨ pos base t ≤ pos base v)) :
    cyc t ∉ (cycSegWalk hc u v).support.tail := by
  rwa [mem_cycSegWalk_tail_pos_of_gt hc huv]

lemma not_mem_cycSegWalk_reverse_tail_pos_le {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {base u v t : Fin L} (hc : IsCycleEmb G L cyc)
    (huv : pos base u ≤ pos base v)
    (ht : ¬ (pos base u ≤ pos base t ∧ pos base t < pos base v)) :
    cyc t ∉ (cycSegWalk hc u v).reverse.support.tail := by
  rwa [mem_cycSegWalk_reverse_tail_pos_of_le hc huv]

lemma not_mem_cycSegWalk_reverse_tail_pos_gt {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {base u v t : Fin L} (hc : IsCycleEmb G L cyc)
    (huv : pos base v < pos base u)
    (ht : ¬ (pos base u ≤ pos base t ∨ pos base t < pos base v)) :
    cyc t ∉ (cycSegWalk hc u v).reverse.support.tail := by
  rwa [mem_cycSegWalk_reverse_tail_pos_of_gt hc huv]

/-- Cycle segments whose endpoints coincide have empty tails. -/
lemma not_mem_cycSegWalk_tail_self {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {base u : Fin L} (hc : IsCycleEmb G L cyc) ⦃t : Fin L⦄ :
    cyc t ∉ (cycSegWalk hc u u).support.tail := by
  intro h
  have h' := (mem_cycSegWalk_tail_iff hc).mp h
  have h0 : fdist u u = 0 := fdist_eq_zero_iff.mpr rfl
  have hfd : fdist u t = 0 := by omega
  exact h'.2 (fdist_eq_zero_iff.mp hfd).symm

/-- A cycle segment whose two endpoints coincide has no interior vertices. -/
lemma false_of_mem_cycSegWalk_tail_of_start_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {base u v t : Fin L} (hc : IsCycleEmb G L cyc)
    (huv : u = v) (hz : cyc t ∈ (cycSegWalk hc u v).support.tail) : False := by
  have hm := (mem_cycSegWalk_tail_iff hc).mp hz
  rw [← huv] at hm
  have h0 : fdist u u = 0 := fdist_eq_zero_iff.mpr rfl
  have hft : fdist u t = 0 := by omega
  exact hm.2 (fdist_eq_zero_iff.mp hft).symm

/-- In the ordered non-adjacent configuration, `w_b = cyc (cPred b)` is not
adjacent to the successor `y⁺ = cyc (cSucc y)`. -/
lemma mem_tail_arc_of_adj {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y z : V} (h : G.Adj x y) :
    z ∈ (Arc.of_adj (G := G) (cyc := cyc) (H := H) h).p.support.tail ↔ z = y := by
  change z ∈ (Walk.cons h Walk.nil).support.tail ↔ z = y
  simp [Walk.support_cons]

lemma edge_arc_tail_disjoint_of_not_mem {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y u v : V} (h : G.Adj x y) {w : G.Walk u v}
    (hnot : y ∉ w.support.tail) :
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) h).p.support.tail.Disjoint w.support.tail := by
  rw [List.disjoint_left]
  intro z hzE hzw
  rw [mem_tail_arc_of_adj] at hzE
  subst z
  exact hnot hzw

/-- Choose the first vertex (in cyclic position from `base`) on the interval
`[p,w]` that is not adjacent to `cyc t`. -/
lemma exists_first_not_adj {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {base p w t : Fin L} (hpw : pos base p ≤ pos base w)
    (hnotw : ¬ G.Adj (cyc w) (cyc t)) :
    ∃ q : Fin L, pos base p ≤ pos base q ∧ pos base q ≤ pos base w ∧
      ¬ G.Adj (cyc q) (cyc t) ∧
      ∀ s : Fin L, pos base p ≤ pos base s → pos base s < pos base q →
        G.Adj (cyc s) (cyc t) := by
  classical
  let T : Finset (Fin L) := Finset.univ.filter fun q =>
    pos base p ≤ pos base q ∧ pos base q ≤ pos base w ∧
      ¬ G.Adj (cyc q) (cyc t)
  have hT : T.Nonempty := by
    refine ⟨w, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ w, hpw, le_rfl, hnotw⟩
  obtain ⟨q, hq, hmin⟩ :=
    Finset.exists_min_image T (fun q : Fin L => pos base q) hT
  rw [Finset.mem_filter] at hq
  obtain ⟨-, hq1, hq2, hq3⟩ := hq
  refine ⟨q, hq1, hq2, hq3, ?_⟩
  intro s hs1 hsq
  by_contra hsadj
  have hsT : s ∈ T := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ s, hs1, le_trans (le_of_lt hsq) hq2, hsadj⟩
  have hle := hmin s hsT
  omega

lemma not_adj_wPred_succ {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hlt : pos c y < pos c y')
    (hy'_le : pos c y' ≤ fdist c c')
    (hne_succ : y' ≠ cSucc y)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y')) :
    ¬ G.Adj (cyc (cPred b)) (cyc (cSucc y)) := by
  intro hadj
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hD2 : 2 ≤ fdist a b := hnext.fdist_ge_two hmax hconn hdisj
  have hDlt : fdist a b < L := fdist_lt a b
  have hy_lt_d : pos c y < fdist c c' := by omega
  have hy_open : OnOpen c c' y := by
    unfold OnOpen
    exact ⟨by change 0 < pos c y; omega, hy_lt_d⟩
  have hypos_succ : pos c (cSucc y) = pos c y + 1 := by
    apply pos_cSucc_of_lt hL
    have hdlt : fdist c c' < L := fdist_lt c c'
    omega
  have hy'_pos : pos c y' = fdist c y' := rfl
  have hyplus_lt_y' : pos c (cSucc y) < pos c y' := by
    rcases lt_or_eq_of_le (show pos c y + 1 ≤ pos c y' by omega) with h | h
    · simpa [hypos_succ] using h
    · exfalso
      apply hne_succ
      apply pos_injective c
      rw [hypos_succ, h]
  have hyplus_lt_d : pos c (cSucc y) < fdist c c' := by omega
  -- `u_a ≠ w_b` from Lemma 6.
  have hne_ua_wb : cyc (cSucc a) ≠ cyc (cPred b) :=
    (lemma6 hmax hconn hdisj hnext hcnext hca hy_open B halpha).1
  have hua_ne_wb : cSucc a ≠ cPred b := by
    intro h
    exact hne_ua_wb (congrArg cyc h)
  -- Position of `u_a` and `w_b` relative to `c`.
  have hc_att : AttIdx G cyc H c := hcnext.att_a
  have hmin_c : fdist c c' ≤ fdist c a := hcnext.min hnext.att_a (Ne.symm hca)
  have hca_ne : a ≠ c := Ne.symm hca
  have hcw_ua : fdist c (cSucc a) = L - pos a c + 1 := by
    have hpua : pos a (cSucc a) = 1 := pos_cSucc_self hL a
    have hpca_ge : 2 ≤ pos a c := by
      have hDle : fdist a b ≤ fdist a c := hnext.min hcnext.att_a hca
      have : fdist a b = pos a b := rfl
      have : fdist a c = pos a c := rfl
      omega
    have hlt_ac : pos a (cSucc a) < pos a c := by omega
    have := fdist_eq_wrap_of_pos_gt a c (cSucc a) hlt_ac
    change fdist c (cSucc a) = L - pos a c + pos a (cSucc a) at this
    rw [hpua] at this
    exact this
  have hp_w1 : pos a (cPred b) = fdist a b - 1 := by
    have h := pos_cPred_of_ne (base := a) (a := b) hnext.ne
    simpa [pos] using h
  have hlt_w1_c : pos a (cPred b) < pos a c := by
    have hDle : fdist a b ≤ fdist a c := hnext.min hcnext.att_a hca
    have : fdist a b = pos a b := rfl
    have : fdist a c = pos a c := rfl
    omega
  have hcw_w1 : fdist c (cPred b) = L - pos a c + pos a (cPred b) := by
    have := fdist_eq_wrap_of_pos_gt a c (cPred b) hlt_w1_c
    change fdist c (cPred b) = L - pos a c + pos a (cPred b) at this
    exact this
  have hcw_ua_lt_w1 : pos c (cSucc a) < pos c (cPred b) := by
    rw [show pos c (cSucc a) = fdist c (cSucc a) from rfl, hcw_ua,
      show pos c (cPred b) = fdist c (cPred b) from rfl, hcw_w1, hp_w1]
    have hD3 : 3 ≤ fdist a b := by
      by_contra hlt3
      have hD : fdist a b = 2 := by omega
      have hw_eq : cPred b = cSucc a := by
        apply pos_injective a
        rw [hp_w1]
        have h : pos a (cSucc a) = 1 := pos_cSucc_self hL a
        omega
      exact hua_ne_wb hw_eq.symm
    omega
  have hyplus_lt_cd : pos c (cSucc y) < fdist c c' := hyplus_lt_d
  have hyplus_lt_ua : pos c (cSucc y) < pos c (cSucc a) := by
    have hge : fdist c c' + 1 ≤ pos c (cSucc a) :=
      pos_cSucc_ge_of_att_ne hmax hconn hdisj hcnext hnext.att_a (Ne.symm hca)
    omega
  -- Distinctness conditions for Lemma 2(2).
  have h_i1j1 : cSucc a ≠ y := by
    intro heq
    have hp := congrArg (pos c) heq
    have hge : fdist c c' + 1 ≤ pos c (cSucc a) :=
      pos_cSucc_ge_of_att_ne hmax hconn hdisj hcnext hnext.att_a (Ne.symm hca)
    rw [hp] at hge
    omega
  have h_j1i2 : cSucc a ≠ cSucc y := by
    intro heq
    have hp := congrArg (pos c) heq
    rw [hypos_succ] at hp
    have hge : fdist c c' + 1 ≤ pos c (cSucc a) :=
      pos_cSucc_ge_of_att_ne hmax hconn hdisj hcnext hnext.att_a (Ne.symm hca)
    omega
  have hcw_y_lt_w1 : pos c y < pos c (cPred b) := by
    have hle : fdist c c' ≤ fdist c a := hmin_c
    have hfa : fdist c a = L - pos a c := by
      have hsum := fdist_add_fdist_eq (i := c) (j := a) hca
      have hpc : fdist a c = pos a c := rfl
      omega
    have hpos_ca_lt : pos c y < L - pos a c := by omega
    have : fdist c (cPred b) = L - pos a c + pos a (cPred b) := hcw_w1
    have hpw_pos : 2 ≤ pos a (cPred b) := by
      have hD3 : 3 ≤ fdist a b := by
        by_contra hlt3
        have hD : fdist a b = 2 := by omega
        have hw_eq : cPred b = cSucc a := by
          apply pos_injective a
          rw [hp_w1]
          have h : pos a (cSucc a) = 1 := pos_cSucc_self hL a
          omega
        exact hua_ne_wb hw_eq.symm
      omega
    have hcw_w1_gt : pos c (cPred b) > L - pos a c := by
      have : pos c (cPred b) = fdist c (cPred b) := rfl
      rw [this, hcw_w1]
      omega
    omega
  have h_i1j2 : cPred b ≠ y := by
    intro heq
    have hp := congrArg (pos c) heq
    omega
  have h_j2i2 : cPred b ≠ cSucc y := by
    intro heq
    have hp := congrArg (pos c) heq
    have hlt1 : pos c (cSucc y) < pos c (cPred b) := by omega
    omega
  have h_j12 : cSucc a ≠ cPred b := hua_ne_wb
  have hUW := lemma2_UW hmax hconn hdisj (i1 := y) (i2 := cSucc y)
    (j1 := cSucc a) (j2 := cPred b) rfl
    ⟨a, hnext.att_a, rfl⟩ ⟨b, hnext.att_b, rfl⟩
    h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 B.symm (Arc.of_adj hadj.symm)
  -- But `w_b` lies after `u_a` relative to `cSucc y`.
  have hyplus_le_ua : pos c (cSucc y) ≤ pos c (cSucc a) := le_of_lt hyplus_lt_ua
  have hua_le_w1 : pos c (cSucc a) ≤ pos c (cPred b) := le_of_lt hcw_ua_lt_w1
  have hfd_ua : fdist (cSucc y) (cSucc a) =
      pos c (cSucc a) - pos c (cSucc y) :=
    fdist_eq_sub_of_pos_le c (cSucc y) (cSucc a) hyplus_le_ua
  have hfd_w1 : fdist (cSucc y) (cPred b) =
      pos c (cPred b) - pos c (cSucc y) :=
    fdist_eq_sub_of_pos_le c (cSucc y) (cPred b) (le_trans hyplus_le_ua hua_le_w1)
  unfold OnOpen at hUW
  rw [hfd_ua, hfd_w1] at hUW
  omega

/-! ## Path-assembly helpers -/

lemma isPath_append4 {G : SimpleGraph V} {a b c d e : V}
    {w1 : G.Walk a b} {w2 : G.Walk b c} {w3 : G.Walk c d} {w4 : G.Walk d e}
    (hp1 : w1.IsPath) (hp2 : w2.IsPath) (hp3 : w3.IsPath) (hp4 : w4.IsPath)
    (h02 : a ∉ w2.support.tail) (h03 : a ∉ w3.support.tail) (h04 : a ∉ w4.support.tail)
    (hd12 : w1.support.tail.Disjoint w2.support.tail)
    (hd13 : w1.support.tail.Disjoint w3.support.tail)
    (hd14 : w1.support.tail.Disjoint w4.support.tail)
    (hd23 : w2.support.tail.Disjoint w3.support.tail)
    (hd24 : w2.support.tail.Disjoint w4.support.tail)
    (hd34 : w3.support.tail.Disjoint w4.support.tail) :
    (((w1.append w2).append w3).append w4).IsPath := by
  have h12 : (w1.append w2).IsPath :=
    isPath_append_of_tail_disjoint hp1 hp2 h02 hd12
  have h123 : ((w1.append w2).append w3).IsPath := by
    apply isPath_append_of_tail_disjoint h12 hp3 h03
    rw [support_tail_append_walk, List.disjoint_append_left]
    exact ⟨hd13, hd23⟩
  apply isPath_append_of_tail_disjoint h123 hp4 h04
  rw [support_tail_append_walk]
  rw [List.disjoint_append_left]
  constructor
  · rw [support_tail_append_walk, List.disjoint_append_left]
    exact ⟨hd14, hd24⟩
  · exact hd34

lemma isPath_append5 {G : SimpleGraph V} {a b c d e f : V}
    {w1 : G.Walk a b} {w2 : G.Walk b c} {w3 : G.Walk c d}
    {w4 : G.Walk d e} {w5 : G.Walk e f}
    (hp1 : w1.IsPath) (hp2 : w2.IsPath) (hp3 : w3.IsPath)
    (hp4 : w4.IsPath) (hp5 : w5.IsPath)
    (h02 : a ∉ w2.support.tail) (h03 : a ∉ w3.support.tail)
    (h04 : a ∉ w4.support.tail) (h05 : a ∉ w5.support.tail)
    (hd12 : w1.support.tail.Disjoint w2.support.tail)
    (hd13 : w1.support.tail.Disjoint w3.support.tail)
    (hd14 : w1.support.tail.Disjoint w4.support.tail)
    (hd15 : w1.support.tail.Disjoint w5.support.tail)
    (hd23 : w2.support.tail.Disjoint w3.support.tail)
    (hd24 : w2.support.tail.Disjoint w4.support.tail)
    (hd25 : w2.support.tail.Disjoint w5.support.tail)
    (hd34 : w3.support.tail.Disjoint w4.support.tail)
    (hd35 : w3.support.tail.Disjoint w5.support.tail)
    (hd45 : w4.support.tail.Disjoint w5.support.tail) :
    ((((w1.append w2).append w3).append w4).append w5).IsPath := by
  have h1234 : (((w1.append w2).append w3).append w4).IsPath :=
    isPath_append4 hp1 hp2 hp3 hp4 h02 h03 h04 hd12 hd13 hd14 hd23 hd24 hd34
  apply isPath_append_of_tail_disjoint h1234 hp5 h05
  rw [support_tail_append_walk]
  rw [List.disjoint_append_left]
  constructor
  · rw [support_tail_append_walk, List.disjoint_append_left]
    constructor
    · rw [support_tail_append_walk, List.disjoint_append_left]
      exact ⟨hd15, hd25⟩
    · exact hd35
  · exact hd45

/-- Class 1 of (12): an arc from `p_1` to `u_l` with `l` at or before `c` in
the cyclic order from `a` produces a longer cycle. -/
lemma false_arc_p1_to_u_l_class1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' l : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hlt : pos c y < pos c y')
    (hy'_le : pos c y' ≤ fdist c c')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y'))
    (Bplus : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc y)))
    (hl : AttIdx G cyc H l) (hla : l ≠ a)
    (B'' : Arc G cyc H (cyc (cSucc (cSucc a))) (cyc (cSucc l)))
    (hclass : pos a l ≤ pos a c) : False := by
  classical
  let hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let p1 : Fin L := cSucc (cSucc a)
  let ul : Fin L := cSucc l
  let yp : Fin L := cSucc y
  have hD2 : 2 ≤ fdist a b := hnext.fdist_ge_two hmax hconn hdisj
  have hDlt : fdist a b < L := fdist_lt a b
  have hDle_c : fdist a b ≤ pos a c := by
    simpa [pos] using hnext.min hcnext.att_a hca
  have hDle_l : fdist a b ≤ pos a l := by
    simpa [pos] using hnext.min hl hla
  have hy_lt_d : pos c y < fdist c c' := by omega
  have hy_open : OnOpen c c' y := by
    unfold OnOpen
    exact ⟨by change 0 < pos c y; omega, hy_lt_d⟩
  have hne_ua_wb : cyc (cSucc a) ≠ cyc (cPred b) :=
    (lemma6 hmax hconn hdisj hnext hcnext hca hy_open B halpha).1
  have hua_ne_wb : cSucc a ≠ cPred b := by
    intro h
    exact hne_ua_wb (congrArg cyc h)
  have hD3 : 3 ≤ fdist a b := by
    by_contra hlt3
    have hD : fdist a b = 2 := by omega
    have hpw : pos a (cPred b) = fdist a b - 1 := by
      have h := pos_cPred_of_ne (base := a) (a := b) hnext.ne
      simpa [pos] using h
    have hpua : pos a (cSucc a) = 1 := pos_cSucc_self hL a
    have hw_eq : cPred b = cSucc a := by
      apply pos_injective a
      omega
    exact hua_ne_wb hw_eq.symm
  have hmin_c : fdist c c' ≤ fdist c a := hcnext.min hnext.att_a (Ne.symm hca)
  have hLc_le : pos a c ≤ L - 2 := by
    have hsum := fdist_add_fdist_eq (i := c) (j := a) hca
    have hfa : fdist c a = L - pos a c := by
      have : fdist a c = pos a c := rfl
      omega
    have hdc := hcnext.fdist_ge_two hmax hconn hdisj
    omega
  have hLl_le : pos a l ≤ L - 2 := le_trans hclass hLc_le
  have hp1_pos : pos a p1 = 2 := by
    have hua1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
    have hltL : pos a (cSucc a) + 1 < L := by omega
    have h := pos_cSucc_of_lt hL (base := a) (t := cSucc a) hltL
    dsimp only [p1]
    omega
  have hul_pos : pos a ul = pos a l + 1 := by
    have hltL : pos a l + 1 < L := by omega
    exact pos_cSucc_of_lt hL (base := a) (t := l) hltL
  have hp1_le_l : pos a p1 ≤ pos a l := by omega
  have hy_pos_add : pos a y = pos a c + pos c y := by
    apply pos_add_of_sum_lt
    have hfa : fdist c a = L - pos a c := by
      have hsum := fdist_add_fdist_eq (i := c) (j := a) hca
      have : fdist a c = pos a c := rfl
      omega
    omega
  have hul_le_y : pos a ul ≤ pos a y := by omega
  have hpl_pos : 0 < pos a l := by
    simpa [pos] using fdist_pos_of_ne (Ne.symm hla)
  have hly : pos a l ≤ pos a y := by
    have hc_lt_y : pos a c < pos a y := by
      rw [hy_pos_add]
      omega
    omega
  have hcy_pos : 2 ≤ pos a y := by omega
  have hyplus_pos_c : pos c yp = pos c y + 1 := by
    dsimp only [yp]
    apply pos_cSucc_of_lt hL (base := c) (t := y)
    have hdlt : fdist c c' < L := fdist_lt c c'
    omega
  have hyplus_le_d : pos c yp ≤ fdist c c' := by
    rcases lt_or_eq_of_le (show pos c y + 1 ≤ pos c y' by omega) with h | h
    · dsimp only [yp]; rw [hyplus_pos_c]; omega
    · dsimp only [yp]; rw [hyplus_pos_c]; omega
  have hyplus_le_fa : pos c yp ≤ fdist c a := le_trans hyplus_le_d hmin_c
  -- Existence of a path through `H` from `a` to `l`.
  obtain ⟨W, zW, hzW, hzWa, hzWl, hzWH⟩ :=
    exists_HPath hcyc hconn hdisj hnext.att_a hl (Ne.symm hla)
  have hWlen : 2 ≤ W.p.length := W.length_ge_two hzW hzWa hzWl
  let segRev : G.Walk (cyc l) (cyc p1) := (cycSegWalk hc p1 l).reverse
  let segUY : G.Walk (cyc ul) (cyc y) := cycSegWalk hc ul y
  let segYA : G.Walk (cyc yp) (cyc a) := cycSegWalk hc yp a
  have hsegRev_path : segRev.IsPath := (cycSegWalk_isPath hc p1 l).reverse
  have hsegUY_path : segUY.IsPath := cycSegWalk_isPath hc ul y
  have hsegYA_path : segYA.IsPath := cycSegWalk_isPath hc yp a
  -- Positional facts for `y⁺`.
  have hyplus_not_a_or_pos : yp = a ∨ pos a yp = pos a y + 1 := by
    by_cases hEq : yp = a
    · exact Or.inl hEq
    · right
      have hne : cSucc y ≠ a := by
        simpa [yp] using hEq
      have := pos_cSucc_of_ne (base := a) (a := y) hne
      simpa [yp, pos] using this
  -- `u_a ≠ l`, `y⁺ ≠ l`, etc.
  have hua_ne_l : cSucc a ≠ l := by
    intro h
    have hp := congrArg (pos a) h
    rw [pos_cSucc_self hL a] at hp
    omega
  have hcyc_ua_ne_cyc_l : cyc (cSucc a) ≠ cyc l := by
    intro h
    exact hua_ne_l (hcyc h)
  have hua_ne_ul : cSucc a ≠ cSucc l := by
    intro h
    exact hla (cSucc_injective h).symm
  have hp1_ne_ul : p1 ≠ ul := by
    intro h
    have hp := congrArg (pos a) h
    dsimp only [p1, ul] at hp
    rw [hp1_pos, hul_pos] at hp
    omega
  have hy_ua_ne : y ≠ cSucc a := by
    intro h
    have hp := congrArg (pos c) h
    have hge : fdist c c' + 1 ≤ pos c (cSucc a) :=
      pos_cSucc_ge_of_att_ne hmax hconn hdisj hcnext hnext.att_a (Ne.symm hca)
    omega
  have hyplus_ua_ne : yp ≠ cSucc a := by
    intro h
    have h' : cSucc y = cSucc a := by simpa [yp] using h
    have hp := congrArg (pos c) h'
    rw [hyplus_pos_c] at hp
    have hge : fdist c c' + 1 ≤ pos c (cSucc a) :=
      pos_cSucc_ge_of_att_ne hmax hconn hdisj hcnext hnext.att_a (Ne.symm hca)
    omega
  have hcyc_ua_ne_cyc_yp : cyc (cSucc a) ≠ cyc yp := by
    intro h
    exact hyplus_ua_ne (hcyc h).symm
  have hyplus_ne_l : yp ≠ l := by
    intro h
    have hp := congrArg (pos a) h
    rcases hyplus_not_a_or_pos with hya | hpadd
    · rw [hya, pos_self] at hp
      omega
    · omega
  have hyplus_ne_ul : yp ≠ ul := by
    intro h
    have hp := congrArg (pos a) h
    rcases hyplus_not_a_or_pos with hya | hpadd
    · rw [hya, pos_self] at hp
      rw [hul_pos] at hp
      omega
    · rw [hul_pos] at hp
      omega
  -- Positivity of arc lengths.
  have hua1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hBlen : 1 ≤ B.p.length := by
    apply isPath_one_le_length_of_ne B.isPath
    intro hEq
    have hidx := hcyc hEq
    have hp := congrArg (pos a) hidx
    rw [hua1] at hp
    have hposy : 2 ≤ pos a y := hcy_pos
    omega
  have hBplen : 1 ≤ Bplus.p.length := by
    apply isPath_one_le_length_of_ne Bplus.isPath
    intro hEq
    have hidx := hcyc hEq
    have hp := congrArg (pos a) hidx
    rw [hua1] at hp
    have hp' : pos a yp = 1 := by simpa [yp] using hp.symm
    rcases hyplus_not_a_or_pos with hya | hpadd
    · rw [hya, pos_self] at hp'
      omega
    · have hposy : 2 ≤ pos a y := hcy_pos
      omega
  have hB''len : 1 ≤ B''.p.length := by
    apply isPath_one_le_length_of_ne B''.isPath
    intro hEq
    have hidx := hcyc hEq
    have hp := congrArg (pos a) hidx
    change pos a p1 = pos a ul at hp
    rw [hp1_pos, hul_pos] at hp
    omega
  -- Helper: `cyc l` is not in the tail of `segYA`.
  have hl_not_segYA : cyc l ∉ segYA.support.tail := by
    by_cases hEq : yp = a
    · intro hz
      have hzA : cyc l ∈ (cycSegWalk hc yp a).support.tail := by
        simpa [segYA] using hz
      exact false_of_mem_cycSegWalk_tail_of_start_eq (base := a) hc hEq hzA
    · have hpos_yp : pos a yp = pos a y + 1 := by
        rcases hyplus_not_a_or_pos with h | h
        · exact absurd h hEq
        · exact h
      have hgt : pos a a < pos a yp := by
        rw [pos_self]
        omega
      apply not_mem_cycSegWalk_tail_pos_gt hc (base := a) (u := yp) (v := a) (t := l) hgt
      rintro (hlt' | hle')
      · omega
      · have h0 : pos a a = 0 := pos_self a
        omega
  -- Helper: `cyc (cSucc a)` is not in tails of segments with positions ≥ 2.
  have hua_not_segRev : cyc (cSucc a) ∉ segRev.support.tail := by
    apply not_mem_cycSegWalk_reverse_tail_pos_le hc (base := a) (u := p1) (v := l)
      (t := cSucc a) hp1_le_l
    rintro ⟨hle, hlt'⟩
    omega
  have hua_not_segUY : cyc (cSucc a) ∉ segUY.support.tail := by
    apply not_mem_cycSegWalk_tail_pos_le hc (base := a) (u := ul) (v := y)
      (t := cSucc a) hul_le_y
    rintro ⟨hle, hle'⟩
    omega
  have hul_not_segYA : cyc ul ∉ segYA.support.tail := by
    by_cases hEq : yp = a
    · intro hz
      have hzA : cyc ul ∈ (cycSegWalk hc yp a).support.tail := by
        simpa [segYA] using hz
      exact false_of_mem_cycSegWalk_tail_of_start_eq (base := a) hc hEq hzA
    · have hpos_yp : pos a yp = pos a y + 1 := by
        rcases hyplus_not_a_or_pos with h | h
        · exact absurd h hEq
        · exact h
      have hgt : pos a a < pos a yp := by
        rw [pos_self]
        omega
      apply not_mem_cycSegWalk_tail_pos_gt hc (base := a) (u := yp) (v := a) (t := ul) hgt
      rintro (hlt' | hle')
      · omega
      · have h0 : pos a a = 0 := pos_self a
        omega
  have hul_not_segYA' : cyc (cSucc l) ∉ segYA.support.tail := by
    simpa [ul] using hul_not_segYA
  -- Helper: `y⁺` is not in `segRev` or `segUY` tails.
  have hyp_not_segRev : cyc yp ∉ segRev.support.tail := by
    apply not_mem_cycSegWalk_reverse_tail_pos_le hc (base := a) (u := p1) (v := l)
      (t := yp) hp1_le_l
    rintro ⟨hle, hlt'⟩
    rcases hyplus_not_a_or_pos with hya | hpadd
    · rw [hya, pos_self] at hle
      omega
    · omega
  have hyp_not_segUY : cyc yp ∉ segUY.support.tail := by
    apply not_mem_cycSegWalk_tail_pos_le hc (base := a) (u := ul) (v := y)
      (t := yp) hul_le_y
    rintro ⟨hlt', hle'⟩
    rcases hyplus_not_a_or_pos with hya | hpadd
    · rw [hya, pos_self] at hlt'
      omega
    · omega
  -- Disjointness of the four pieces of the `a → y` path.
  have hD_W_segRev : W.p.support.tail.Disjoint segRev.support.tail := by
    refine HPath.tail_disjoint_of_tail_C W hdisj ?_ ?_
    · intro z hz
      exact cycSegWalk_reverse_tail_mem_Cmem hc p1 l (by simpa [segRev] using hz)
    · simpa [segRev] using start_not_mem_tail hsegRev_path
  have hd_W_B'' : W.p.support.tail.Disjoint B''.p.support.tail := by
    have h := arc_tail_disjoint_HPath_tail B'' W hdisj (by
      intro heq
      have hi := hcyc heq
      exact cSucc_ne_self hL l hi)
    exact h.symm
  have hd_W_segUY : W.p.support.tail.Disjoint segUY.support.tail := by
    refine HPath.tail_disjoint_of_tail_C W hdisj ?_ ?_
    · intro z hz
      exact cycSegWalk_tail_mem_Cmem hc ul y (by simpa [segUY] using hz)
    · intro hz
      have hz' : cyc l ∈ (cycSegWalk hc ul y).support.tail := by
        simpa [segUY] using hz
      have hm := (mem_cycSegWalk_tail_pos_of_le hc (base := a) hul_le_y).mp hz'
      omega
  have hd_segRev_B'' : segRev.support.tail.Disjoint B''.p.support.tail := by
    have hnot : cyc (cSucc l) ∉ segRev.support.tail := by
      intro hz
      have hz' : cyc (cSucc l) ∈ (cycSegWalk hc p1 l).reverse.support.tail := by
        simpa [segRev] using hz
      have hm := (mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hp1_le_l).mp hz'
      have hulpos : pos a (cSucc l) = pos a l + 1 := hul_pos
      omega
    have h := arc_tail_disjoint_of_tail_C B'' ⟨cSucc l, rfl⟩
      (by
        intro z hz
        exact cycSegWalk_reverse_tail_mem_Cmem hc p1 l (by simpa [segRev] using hz))
      hnot
    exact h.symm
  have hd_segRev_segUY : segRev.support.tail.Disjoint segUY.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc p1 l
      (by simpa [segRev] using hz1)
    have hz1' : cyc t ∈ (cycSegWalk hc p1 l).reverse.support.tail := by
      simpa [segRev] using hz1
    have hz2' : cyc t ∈ (cycSegWalk hc ul y).support.tail := by
      simpa [segUY] using hz2
    have hm1 := (mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hp1_le_l).mp hz1'
    have hm2 := (mem_cycSegWalk_tail_pos_of_le hc (base := a) hul_le_y).mp hz2'
    omega
  have hd_B''_segUY : B''.p.support.tail.Disjoint segUY.support.tail := by
    have h := arc_tail_disjoint_of_tail_C B'' ⟨ul, rfl⟩
      (by
        intro z hz
        exact cycSegWalk_tail_mem_Cmem hc ul y (by simpa [segUY] using hz))
      (by simpa [segUY] using start_not_mem_tail hsegUY_path)
    exact h
  -- Assemble the first chain `P : a → y`.
  let P : Chain V G (cyc a) (cyc y) :=
    Chain.cons W.p (Chain.cons segRev (Chain.cons B''.p
      (Chain.cons segUY (Chain.nil (G := G) (cyc y)))))
  have hPpath : P.AllPath :=
    ⟨W.isPath, hsegRev_path, B''.isPath, hsegUY_path, trivial⟩
  have hPpair : P.PairTail :=
    chain4_pairTail W.p segRev B''.p segUY
      hD_W_segRev hd_W_B'' hd_W_segUY
      hd_segRev_B'' hd_segRev_segUY hd_B''_segUY
  -- Disjointness of the three pieces of the `y → a` path.
  have hd_Bsymm_Bplus : B.p.reverse.support.tail.Disjoint Bplus.p.support.tail := by
    have hxC : Cmem cyc (cyc (cSucc a)) := ⟨cSucc a, rfl⟩
    exact arc_reverse_tail_disjoint_same_start_consec_ends hmax B Bplus hxC
      hcyc_ua_ne_cyc_yp
  have hd_Bsymm_segYA : B.p.reverse.support.tail.Disjoint segYA.support.tail := by
    refine arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ ?_ ?_
    · intro z hz
      exact cycSegWalk_tail_mem_Cmem hc yp a (by simpa [segYA] using hz)
    · intro hz
      have hzA : cyc (cSucc a) ∈ (cycSegWalk hc yp a).support.tail := by
        simpa [segYA] using hz
      by_cases hEq : yp = a
      · exact false_of_mem_cycSegWalk_tail_of_start_eq (base := a) hc hEq hzA
      · have hpos_yp : pos a yp = pos a y + 1 := by
          rcases hyplus_not_a_or_pos with h | h
          · exact absurd h hEq
          · exact h
        have hgt : pos a a < pos a yp := by
          rw [pos_self]; omega
        have hm := (mem_cycSegWalk_tail_pos_of_gt hc (base := a) hgt).mp hzA
        have hua1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
        have h0 : pos a a = 0 := pos_self a
        omega
  have hd_Bplus_segYA : Bplus.p.support.tail.Disjoint segYA.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bplus ⟨yp, rfl⟩ ?_ ?_
    · intro z hz
      exact cycSegWalk_tail_mem_Cmem hc yp a (by simpa [segYA] using hz)
    · exact start_not_mem_tail hsegYA_path
  -- Assemble the second chain `Q : y → a`.
  let Q : Chain V G (cyc y) (cyc a) :=
    Chain.cons B.symm.p (Chain.cons Bplus.p
      (Chain.cons segYA (Chain.nil (G := G) (cyc a))))
  have hQpath : Q.AllPath :=
    ⟨B.isPath.reverse, Bplus.isPath, hsegYA_path, trivial⟩
  have hQpair : Q.PairTail :=
    chain3_pairTail B.symm.p Bplus.p segYA
      hd_Bsymm_Bplus hd_Bsymm_segYA hd_Bplus_segYA
  -- Cross disjointness between `P` and `Q`.
  have hd_W_Bsymm : W.p.support.tail.Disjoint B.symm.p.support.tail := by
    have h := arc_reverse_tail_disjoint_HPath_tail B W hdisj
      ⟨cSucc a, rfl⟩ hcyc_ua_ne_cyc_l
    exact h.symm
  have hd_W_Bplus : W.p.support.tail.Disjoint Bplus.p.support.tail := by
    have h := arc_tail_disjoint_HPath_tail Bplus W hdisj (by
      intro heq
      have hi := hcyc heq
      exact hyplus_ne_l hi)
    exact h.symm
  have hd_W_segYA : W.p.support.tail.Disjoint segYA.support.tail := by
    refine HPath.tail_disjoint_of_tail_C W hdisj ?_ hl_not_segYA
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc yp a (by simpa [segYA] using hz)
  have hd_segRev_Bsymm : segRev.support.tail.Disjoint B.symm.p.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩
      (by
        intro z hz
        exact cycSegWalk_reverse_tail_mem_Cmem hc p1 l (by simpa [segRev] using hz))
      hua_not_segRev
    exact h.symm
  have hd_segRev_Bplus : segRev.support.tail.Disjoint Bplus.p.support.tail := by
    have h := arc_tail_disjoint_of_tail_C Bplus ⟨yp, rfl⟩
      (by
        intro z hz
        exact cycSegWalk_reverse_tail_mem_Cmem hc p1 l (by simpa [segRev] using hz))
      hyp_not_segRev
    exact h.symm
  have hd_segRev_segYA : segRev.support.tail.Disjoint segYA.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have hz1' : z ∈ (cycSegWalk hc p1 l).reverse.support.tail := by
      simpa [segRev] using hz1
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc p1 l hz1'
    have hm1 := (mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hp1_le_l).mp hz1'
    have hzA : cyc t ∈ (cycSegWalk hc yp a).support.tail := by
      simpa [segYA] using hz2
    by_cases hEq : yp = a
    · exact false_of_mem_cycSegWalk_tail_of_start_eq (base := a) hc hEq hzA
    · have hpos_yp : pos a yp = pos a y + 1 := by
        rcases hyplus_not_a_or_pos with h | h
        · exact absurd h hEq
        · exact h
      have hgt : pos a a < pos a yp := by rw [pos_self]; omega
      have hm2 := (mem_cycSegWalk_tail_pos_of_gt hc (base := a) hgt).mp hzA
      rcases hm2 with hlt2 | hle2
      · omega
      · have h0 : pos a a = 0 := pos_self a
        omega
  have hd_B''_Bsymm : B''.p.support.tail.Disjoint B.symm.p.support.tail := by
    have h := arc_reverse_tail_disjoint_of_consec_starts hmax
      (i := cSucc a) (y1 := cyc y) (y2 := cyc (cSucc l))
      ⟨cSucc a, rfl⟩ ⟨y, rfl⟩ ⟨cSucc l, rfl⟩ (by
        intro heq
        exact hua_ne_ul (hcyc heq))
      B B''
    exact h.symm
  have hd_B''_Bplus : B''.p.support.tail.Disjoint Bplus.p.support.tail := by
    have h := arc_tail_disjoint_arc_of_consec hmax
      (i := cSucc a) (y1 := cyc yp) (y2 := cyc (cSucc l))
      Bplus B'' ⟨yp, rfl⟩ ⟨cSucc l, rfl⟩ (by
        intro heq
        exact hyplus_ne_ul (hcyc heq))
    exact h.symm
  have hd_B''_segYA : B''.p.support.tail.Disjoint segYA.support.tail := by
    refine arc_tail_disjoint_of_tail_C B'' ⟨ul, rfl⟩ ?_ ?_
    · intro z hz
      exact cycSegWalk_tail_mem_Cmem hc yp a (by simpa [segYA] using hz)
    · exact hul_not_segYA'
  have hd_segUY_Bsymm : segUY.support.tail.Disjoint B.symm.p.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩
      (by
        intro z hz
        exact cycSegWalk_tail_mem_Cmem hc ul y (by simpa [segUY] using hz))
      hua_not_segUY
    exact h.symm
  have hd_segUY_Bplus : segUY.support.tail.Disjoint Bplus.p.support.tail := by
    have h := arc_tail_disjoint_of_tail_C Bplus ⟨yp, rfl⟩
      (by
        intro z hz
        exact cycSegWalk_tail_mem_Cmem hc ul y (by simpa [segUY] using hz))
      hyp_not_segUY
    exact h.symm
  have hd_segUY_segYA : segUY.support.tail.Disjoint segYA.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have hz1' : z ∈ (cycSegWalk hc ul y).support.tail := by
      simpa [segUY] using hz1
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc ul y hz1'
    have hm1 := (mem_cycSegWalk_tail_pos_of_le hc (base := a) hul_le_y).mp hz1'
    have hzA : cyc t ∈ (cycSegWalk hc yp a).support.tail := by
      simpa [segYA] using hz2
    by_cases hEq : yp = a
    · exact false_of_mem_cycSegWalk_tail_of_start_eq (base := a) hc hEq hzA
    · have hpos_yp : pos a yp = pos a y + 1 := by
        rcases hyplus_not_a_or_pos with h | h
        · exact absurd h hEq
        · exact h
      have hgt : pos a a < pos a yp := by rw [pos_self]; omega
      have hm2 := (mem_cycSegWalk_tail_pos_of_gt hc (base := a) hgt).mp hzA
      rcases hm2 with hlt2 | hle2
      · omega
      · have h0 : pos a a = 0 := pos_self a
        omega
  have hcross : ∀ u ∈ P.tails, ∀ v ∈ Q.tails, u.Disjoint v := by
    intro u hu v hv
    simp only [P, Q, Chain.tails, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl
    · exact hd_W_Bsymm
    · exact hd_W_Bplus
    · exact hd_W_segYA
    · exact hd_segRev_Bsymm
    · exact hd_segRev_Bplus
    · exact hd_segRev_segYA
    · exact hd_B''_Bsymm
    · exact hd_B''_Bplus
    · exact hd_B''_segYA
    · exact hd_segUY_Bsymm
    · exact hd_segUY_Bplus
    · exact hd_segUY_segYA
  -- Start/end not in their own chains.
  have ha_not_tails : cyc a ∉ P.tails.flatten := by
    intro hm
    simp only [P, Chain.tails, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hm
    rcases hm with h1 | h2 | h3 | h4
    · exact start_not_mem_tail W.isPath h1
    · have hpos := (mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hp1_le_l).mp
        (by simpa [segRev] using h2)
      have hua1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
      have hp1pos : pos a p1 = 2 := hp1_pos
      have h0 : pos a a = 0 := pos_self a
      omega
    · have heq : cyc a = cyc ul :=
        arc_Cmem_of_mem_tail B'' ⟨ul, rfl⟩ h3 ⟨a, rfl⟩
      have hi := hcyc heq
      have hp := congrArg (pos a) hi
      rw [pos_self, hul_pos] at hp
      omega
    · have hm2 := (mem_cycSegWalk_tail_pos_of_le hc (base := a) hul_le_y).mp
        (by simpa [segUY] using h4)
      have h0 : pos a a = 0 := pos_self a
      omega
  have hy_not_tails : cyc y ∉ Q.tails.flatten := by
    intro hm
    simp only [Q, Chain.tails, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hm
    rcases hm with h1 | h2 | h3
    · exact start_not_mem_tail B.isPath.reverse h1
    · have heq : cyc y = cyc yp :=
        arc_Cmem_of_mem_tail Bplus ⟨yp, rfl⟩ h2 ⟨y, rfl⟩
      have hi := hcyc heq
      exact (cSucc_ne_self hL y) hi.symm
    · have hzA : cyc y ∈ (cycSegWalk hc yp a).support.tail := by
        simpa [segYA] using h3
      by_cases hEq : yp = a
      · exact false_of_mem_cycSegWalk_tail_of_start_eq (base := a) hc hEq hzA
      · have hpos_yp : pos a yp = pos a y + 1 := by
          rcases hyplus_not_a_or_pos with h | h
          · exact absurd h hEq
          · exact h
        have hgt : pos a a < pos a yp := by rw [pos_self]; omega
        have hm2 := (mem_cycSegWalk_tail_pos_of_gt hc (base := a) hgt).mp hzA
        have h0 : pos a a = 0 := pos_self a
        omega
  -- Length bounds and sum.
  have hPtot : P.totalLength = W.p.length + segRev.length + B''.p.length + segUY.length := by
    simp [P, Chain.totalLength, Nat.add_assoc]
  have hQtot : Q.totalLength = B.symm.p.length + Bplus.p.length + segYA.length := by
    simp [Q, Chain.totalLength, Nat.add_assoc]
  have hsegRev_len : segRev.length = pos a l - 2 := by
    dsimp only [segRev]
    rw [Walk.length_reverse, cycSegWalk_length_eq_pos_sub hc hp1_le_l, hp1_pos]
  have hsegUY_len : segUY.length = pos a y - pos a (cSucc l) := by
    dsimp only [segUY]
    exact cycSegWalk_length_eq_pos_sub hc hul_le_y
  have hsegYA_len : segYA.length = L - pos a c - pos c y - 1 := by
    have hlen_c : segYA.length = pos c a - pos c (cSucc y) :=
      cycSegWalk_length_eq_pos_sub hc hyplus_le_fa
    have hpa : pos c a = L - pos a c := by
      have hsum := fdist_add_fdist_eq (i := c) (j := a) hca
      have : fdist a c = pos a c := rfl
      change fdist c a = L - pos a c
      omega
    rw [hlen_c, hpa, hyplus_pos_c]
    omega
  have hBrevlen : B.symm.p.length = B.p.length := Walk.length_reverse B.p
  have hlen : L < P.totalLength + Q.totalLength := by
    rw [hPtot, hQtot, hsegRev_len, hsegUY_len, hsegYA_len, hBrevlen, hul_pos, hy_pos_add]
    omega
  have hlP : 1 < P.totalLength := by
    rw [hPtot]
    omega
  have hlQ : 1 < Q.totalLength := by
    rw [hQtot]
    omega
  exact Chain.false_of_two_chains hmax P Q hPpath hQpath hPpair hQpair
    ha_not_tails hy_not_tails hcross hlP hlQ hlen

/-- Class 2 of (12): an arc from `p_1` to `u_l` with `l` strictly after `c`
in the cyclic order from `a` produces a longer cycle. -/
lemma false_arc_p1_to_u_l_class2 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' l : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hlt : pos c y < pos c y')
    (hy'_le : pos c y' ≤ fdist c c')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y'))
    (Bplus : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc y)))
    (hl : AttIdx G cyc H l) (hla : l ≠ a)
    (B'' : Arc G cyc H (cyc (cSucc (cSucc a))) (cyc (cSucc l)))
    (hclass : pos a c < pos a l) : False := by
  classical
  let hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let p1 : Fin L := cSucc (cSucc a)
  let ul : Fin L := cSucc l
  let yp : Fin L := cSucc y
  have hD2 : 2 ≤ fdist a b := hnext.fdist_ge_two hmax hconn hdisj
  have hDlt : fdist a b < L := fdist_lt a b
  have hDle_c : fdist a b ≤ pos a c := by
    simpa [pos] using hnext.min hcnext.att_a hca
  have hy_lt_d : pos c y < fdist c c' := by omega
  have hy_open : OnOpen c c' y := by
    unfold OnOpen
    exact ⟨by change 0 < pos c y; omega, hy_lt_d⟩
  have hne_ua_wb : cyc (cSucc a) ≠ cyc (cPred b) :=
    (lemma6 hmax hconn hdisj hnext hcnext hca hy_open B halpha).1
  have hua_ne_wb : cSucc a ≠ cPred b := by
    intro h
    exact hne_ua_wb (congrArg cyc h)
  have hD3 : 3 ≤ fdist a b := by
    by_contra hlt3
    have hD : fdist a b = 2 := by omega
    have hpw : pos a (cPred b) = fdist a b - 1 := by
      have h := pos_cPred_of_ne (base := a) (a := b) hnext.ne
      simpa [pos] using h
    have hpua : pos a (cSucc a) = 1 := pos_cSucc_self hL a
    have hw_eq : cPred b = cSucc a := by
      apply pos_injective a
      omega
    exact hua_ne_wb hw_eq.symm
  have hmin_c : fdist c c' ≤ fdist c a := hcnext.min hnext.att_a (Ne.symm hca)
  have hpl_pos : 0 < pos a l := by
    simpa [pos] using fdist_pos_of_ne (Ne.symm hla)
  have hl_ge3 : 3 ≤ pos a l := by omega
  have hy_pos_add : pos a y = pos a c + pos c y := by
    apply pos_add_of_sum_lt
    have hfa : fdist c a = L - pos a c := by
      have hsum := fdist_add_fdist_eq (i := c) (j := a) hca
      have : fdist a c = pos a c := rfl
      omega
    omega
  have hcy_pos : 3 ≤ pos a y := by omega
  have hlc_ne : l ≠ c := by
    intro hEq
    rw [hEq] at hclass
    exact lt_irrefl _ hclass
  have hfdl : fdist c l = pos a l - pos a c :=
    fdist_eq_sub_of_pos_le a c l hclass.le
  have hcy_lt_fdl : pos c y < fdist c l := by
    have hd := hcnext.min hl hlc_ne
    omega
  have hylt : pos a y < pos a l := by
    rw [hy_pos_add]
    omega
  have hua1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hp1_pos : pos a p1 = 2 := by
    have hltL : pos a (cSucc a) + 1 < L := by omega
    have h := pos_cSucc_of_lt hL (base := a) (t := cSucc a) hltL
    dsimp only [p1]
    omega
  have hyplus_pos_c : pos c yp = pos c y + 1 := by
    dsimp only [yp]
    apply pos_cSucc_of_lt hL (base := c) (t := y)
    have hdlt : fdist c c' < L := fdist_lt c c'
    omega
  have hyp_ne_a : yp ≠ a := by
    intro hEq
    have hcs : cSucc y = a := by simpa [yp] using hEq
    have hpred : pos a y = L - 1 :=
      pos_eq_pred_of_cSucc_eq_base hL (base := a) (a := y) hcs
    have hLl : pos a l < L := pos_lt a l
    omega
  have hyp_a_pos : pos a yp = pos a y + 1 := by
    have hne : cSucc y ≠ a := hyp_ne_a
    have h := pos_cSucc_of_ne (base := a) (a := y) hne
    simpa [yp] using h
  have hp1_le_y : pos a p1 ≤ pos a y := by omega
  have hp1_le_yp : pos a p1 ≤ pos a yp := by omega
  have hcyp_le_d : pos c yp ≤ fdist c c' := by omega
  have hcyp_le_l : pos c yp ≤ fdist c l := by
    have hd := hcnext.min hl hlc_ne
    omega
  have hsum_lt : pos a c + pos c yp < L := by
    have hLl : pos a l < L := pos_lt a l
    omega
  have hcyp_a_eq : pos a yp = pos a c + pos c yp := pos_add_of_sum_lt hsum_lt
  have hyp_le_l : pos a yp ≤ pos a l := by omega
  have hposul_of_ne : ul ≠ a → pos a ul = pos a l + 1 := by
    intro hne
    have h' : cSucc l ≠ a := hne
    have h := pos_cSucc_of_ne (base := a) (a := l) h'
    simpa [ul] using h
  have hul_eq_or : ul = a ∨ pos a ul = pos a l + 1 := by
    by_cases h : ul = a
    · exact Or.inl h
    · exact Or.inr (hposul_of_ne h)
  have hp1_ne_ul : p1 ≠ ul := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hp1_pos] at hp
    rcases hul_eq_or with hul | hulpos
    · rw [hul, pos_self] at hp
      omega
    · rw [hulpos] at hp
      omega
  have hy_ne_ul : y ≠ ul := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rcases hul_eq_or with hul | hulpos
    · rw [hul, pos_self] at hp
      omega
    · rw [hulpos] at hp
      omega
  have hyplus_ne_p1 : yp ≠ p1 := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hyp_a_pos, hp1_pos] at hp
    omega
  have hyplus_ne_ua : yp ≠ cSucc a := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hyp_a_pos, hua1] at hp
    omega
  have hcyc_ua_ne_cyc_yp : cyc (cSucc a) ≠ cyc yp := by
    intro hEq
    exact hyplus_ne_ua (hcyc hEq).symm
  -- Arc-length positivity.
  have hBlen : 1 ≤ B.p.length := by
    apply isPath_one_le_length_of_ne B.isPath
    intro hEq
    have hidx := hcyc hEq
    have hp := congrArg (pos a) hidx
    rw [hua1] at hp
    omega
  have hBplen : 1 ≤ Bplus.p.length := by
    apply isPath_one_le_length_of_ne Bplus.isPath
    intro hEq
    have hidx := hcyc hEq
    have hp := congrArg (pos a) hidx
    rw [hua1] at hp
    have hp' : pos a yp = 1 := by simpa [yp] using hp.symm
    omega
  have hB''len : 1 ≤ B''.p.length := by
    apply isPath_one_le_length_of_ne B''.isPath
    intro hEq
    have hidx := hcyc hEq
    exact hp1_ne_ul hidx
  -- A path through `H` from `a` to `l`.
  obtain ⟨W, zW, hzW, hzWa, hzWl, hzWH⟩ :=
    exists_HPath hcyc hconn hdisj hnext.att_a hl (Ne.symm hla)
  have hWlen : 2 ≤ W.p.length := W.length_ge_two hzW hzWa hzWl
  -- The three cycle segments in the constructed cycle.
  let segYpL : G.Walk (cyc yp) (cyc l) := cycSegWalk hc yp l
  let segAUL : G.Walk (cyc a) (cyc ul) := (cycSegWalk hc ul a).reverse
  let segP1Y : G.Walk (cyc p1) (cyc y) := cycSegWalk hc p1 y
  have hsegYpL_path : segYpL.IsPath := cycSegWalk_isPath hc yp l
  have hsegAUL_path : segAUL.IsPath := (cycSegWalk_isPath hc ul a).reverse
  have hsegP1Y_path : segP1Y.IsPath := cycSegWalk_isPath hc p1 y
  have mem_YpL : ∀ {t : Fin L},
      cyc t ∈ segYpL.support.tail ↔ pos a yp < pos a t ∧ pos a t ≤ pos a l := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := yp) (v := l)
      (t := t) hyp_le_l
    simpa [segYpL] using h
  have mem_P1Y : ∀ {t : Fin L},
      cyc t ∈ segP1Y.support.tail ↔ pos a p1 < pos a t ∧ pos a t ≤ pos a y := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := p1) (v := y)
      (t := t) hp1_le_y
    simpa [segP1Y] using h
  have hnot_YpL_of_le : ∀ {t : Fin L}, pos a t ≤ pos a yp →
      cyc t ∉ segYpL.support.tail := by
    intro t ht hz
    have hm := (mem_YpL (t := t)).mp hz
    omega
  have hnot_P1Y_of_le : ∀ {t : Fin L}, pos a t ≤ pos a p1 →
      cyc t ∉ segP1Y.support.tail := by
    intro t ht hz
    have hm := (mem_P1Y (t := t)).mp hz
    omega
  have hnot_P1Y_of_gt : ∀ {t : Fin L}, pos a y < pos a t →
      cyc t ∉ segP1Y.support.tail := by
    intro t ht hz
    have hm := (mem_P1Y (t := t)).mp hz
    omega
  have hnot_AUL_empty : ∀ (hlast : ul = a) {t : Fin L},
      cyc t ∉ segAUL.support.tail := by
    intro hlast t hz
    have hz' : cyc t ∈ (cycSegWalk hc ul a).reverse.support.tail := by
      simpa [segAUL] using hz
    have hm := (mem_cycSegWalk_reverse_tail_iff hc).mp hz'
    rw [hlast] at hm
    have hft : fdist a t = 0 := by
      have h0 : fdist a a = 0 := fdist_eq_zero_iff.mpr rfl
      omega
    exact hm.2 (fdist_eq_zero_iff.mp hft).symm
  have hnot_AUL_lt : ∀ {t : Fin L}, pos a t < pos a l + 1 →
      cyc t ∉ segAUL.support.tail := by
    intro t ht hz
    by_cases hlast : ul = a
    · exact hnot_AUL_empty hlast hz
    · have hposul := hposul_of_ne hlast
      have hz' : cyc t ∈ (cycSegWalk hc ul a).reverse.support.tail := by
        simpa [segAUL] using hz
      have hgt : pos a a < pos a ul := by
        rw [pos_self, hposul]
        omega
      have hm := (mem_cycSegWalk_reverse_tail_pos_of_gt hc (base := a) hgt).mp hz'
      rcases hm with hge | hlt0
      · omega
      · have h0 : pos a a = 0 := pos_self a
        omega
  have hnot_YpL_ua : cyc (cSucc a) ∉ segYpL.support.tail := by
    apply hnot_YpL_of_le
    omega
  have hnot_YpL_p1 : cyc p1 ∉ segYpL.support.tail := by
    apply hnot_YpL_of_le
    omega
  have hnot_YpL_a : cyc a ∉ segYpL.support.tail := by
    apply hnot_YpL_of_le
    have h0 : pos a a = 0 := pos_self a
    omega
  have hnot_P1Y_ua : cyc (cSucc a) ∉ segP1Y.support.tail := by
    apply hnot_P1Y_of_le
    omega
  have hnot_P1Y_a : cyc a ∉ segP1Y.support.tail := by
    apply hnot_P1Y_of_le
    have h0 : pos a a = 0 := pos_self a
    omega
  have hnot_P1Y_yp : cyc yp ∉ segP1Y.support.tail := by
    apply hnot_P1Y_of_gt
    omega
  have hnot_AUL_ua : cyc (cSucc a) ∉ segAUL.support.tail := by
    apply hnot_AUL_lt
    omega
  have hnot_AUL_yp : cyc yp ∉ segAUL.support.tail := by
    apply hnot_AUL_lt
    omega
  have hnot_AUL_p1 : cyc p1 ∉ segAUL.support.tail := by
    apply hnot_AUL_lt
    omega
  -- Cycle-vertex tail carousel for the three segments.
  have hwC_YpL : ∀ z ∈ segYpL.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc yp l (by simpa [segYpL] using hz)
  have hwC_AUL : ∀ z ∈ segAUL.support.tail, Cmem cyc z := by
    intro z hz
    have hz' : z ∈ (cycSegWalk hc ul a).reverse.support.tail := by
      simpa [segAUL] using hz
    exact cycSegWalk_reverse_tail_mem_Cmem hc ul a hz'
  have hwC_P1Y : ∀ z ∈ segP1Y.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc p1 y (by simpa [segP1Y] using hz)
  -- Disjointness of the four pieces of the `y → a` chain.
  have hd_P1_P2 : B.p.reverse.support.tail.Disjoint Bplus.p.support.tail :=
    arc_reverse_tail_disjoint_same_start_consec_ends hmax B Bplus
      ⟨cSucc a, rfl⟩ hcyc_ua_ne_cyc_yp
  have hd_P1_P3 : B.p.reverse.support.tail.Disjoint segYpL.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_YpL hnot_YpL_ua
  have hd_P1_P4 : B.p.reverse.support.tail.Disjoint W.symm.p.support.tail := by
    refine arc_reverse_tail_disjoint_HPath_tail B W.symm hdisj ⟨cSucc a, rfl⟩ ?_
    intro hEq
    exact cSucc_ne_self hL a (hcyc hEq)
  have hd_P2_P3 : Bplus.p.support.tail.Disjoint segYpL.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bplus ⟨yp, rfl⟩ hwC_YpL ?_
    exact start_not_mem_tail hsegYpL_path
  have hd_P2_P4 : Bplus.p.support.tail.Disjoint W.symm.p.support.tail := by
    refine arc_tail_disjoint_HPath_tail Bplus W.symm hdisj ?_
    intro hEq
    have hidx := hcyc hEq
    have hp := congrArg (pos a) hidx
    rw [hyp_a_pos, pos_self] at hp
    omega
  have hd_P3_P4 : segYpL.support.tail.Disjoint W.symm.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C W.symm hdisj hwC_YpL hnot_YpL_a
    exact h.symm
  -- Disjointness of the three pieces of the `a → y` chain.
  have hd_Q1_Q2 : segAUL.support.tail.Disjoint B''.symm.p.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B'' ⟨p1, rfl⟩ hwC_AUL hnot_AUL_p1
    exact h.symm
  have hd_Q2_Q3 : B''.symm.p.support.tail.Disjoint segP1Y.support.tail := by
    refine arc_reverse_tail_disjoint_of_tail_C B'' ⟨p1, rfl⟩ hwC_P1Y ?_
    exact start_not_mem_tail hsegP1Y_path
  have hd_Q1_Q3 : segAUL.support.tail.Disjoint segP1Y.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have hz1' : z ∈ (cycSegWalk hc ul a).reverse.support.tail := by
      simpa [segAUL] using hz1
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc ul a hz1'
    have hz2' : cyc t ∈ (cycSegWalk hc p1 y).support.tail := by
      simpa [segP1Y] using hz2
    have hm2 := (mem_cycSegWalk_tail_pos_of_le hc (base := a) hp1_le_y).mp hz2'
    by_cases hlast : ul = a
    · exact hnot_AUL_empty hlast hz1
    · have hposul := hposul_of_ne hlast
      have hgt : pos a a < pos a ul := by
        rw [pos_self, hposul]
        omega
      have hm1 := (mem_cycSegWalk_reverse_tail_pos_of_gt hc (base := a) hgt).mp hz1'
      rcases hm1 with hge | hlt0
      · omega
      · have h0 : pos a a = 0 := pos_self a
        omega
  -- Cross disjointness between the two chains.
  have hd_P1_Q1 : B.p.reverse.support.tail.Disjoint segAUL.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_AUL hnot_AUL_ua
  have hd_P1_Q2 : B.p.reverse.support.tail.Disjoint B''.symm.p.support.tail :=
    arc_reverse_tail_disjoint_arc_reverse_tail_of_consec hmax
      (i := cSucc a) (j1 := y) (j2 := ul) B B'' hy_ne_ul
  have hd_P1_Q3 : B.p.reverse.support.tail.Disjoint segP1Y.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_P1Y hnot_P1Y_ua
  have hd_P2_Q1 : Bplus.p.support.tail.Disjoint segAUL.support.tail :=
    arc_tail_disjoint_of_tail_C Bplus ⟨yp, rfl⟩ hwC_AUL hnot_AUL_yp
  have hd_P2_Q2 : Bplus.p.support.tail.Disjoint B''.symm.p.support.tail := by
    refine arc_tail_disjoint_reverse_arc_of_consec hmax
      (i := cSucc a) (y1 := cyc yp) (y2 := cyc ul) Bplus B''
      ⟨yp, rfl⟩ ⟨ul, rfl⟩ ?_
    intro hEq
    exact hyplus_ne_p1 (hcyc hEq)
  have hd_P2_Q3 : Bplus.p.support.tail.Disjoint segP1Y.support.tail :=
    arc_tail_disjoint_of_tail_C Bplus ⟨yp, rfl⟩ hwC_P1Y hnot_P1Y_yp
  have hd_P3_Q1 : segYpL.support.tail.Disjoint segAUL.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have hz1' : z ∈ (cycSegWalk hc yp l).support.tail := by
      simpa [segYpL] using hz1
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc yp l hz1'
    have hm1 := (mem_cycSegWalk_tail_pos_of_le hc (base := a) hyp_le_l).mp hz1'
    by_cases hlast : ul = a
    · exact hnot_AUL_empty hlast hz2
    · have hposul := hposul_of_ne hlast
      have hz2' : cyc t ∈ (cycSegWalk hc ul a).reverse.support.tail := by
        simpa [segAUL] using hz2
      have hgt : pos a a < pos a ul := by
        rw [pos_self, hposul]
        omega
      have hm2 := (mem_cycSegWalk_reverse_tail_pos_of_gt hc (base := a) hgt).mp hz2'
      rcases hm2 with hge | hlt0
      · omega
      · have h0 : pos a a = 0 := pos_self a
        omega
  have hd_P3_Q2 : segYpL.support.tail.Disjoint B''.symm.p.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B'' ⟨p1, rfl⟩ hwC_YpL hnot_YpL_p1
    exact h.symm
  have hd_P3_Q3 : segYpL.support.tail.Disjoint segP1Y.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have hz1' : z ∈ (cycSegWalk hc yp l).support.tail := by
      simpa [segYpL] using hz1
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc yp l hz1'
    have hm1 := (mem_cycSegWalk_tail_pos_of_le hc (base := a) hyp_le_l).mp hz1'
    have hz2' : cyc t ∈ (cycSegWalk hc p1 y).support.tail := by
      simpa [segP1Y] using hz2
    have hm2 := (mem_cycSegWalk_tail_pos_of_le hc (base := a) hp1_le_y).mp hz2'
    omega
  have hd_P4_Q1 : W.symm.p.support.tail.Disjoint segAUL.support.tail := by
    refine HPath.tail_disjoint_of_tail_C W.symm hdisj hwC_AUL ?_
    exact start_not_mem_tail hsegAUL_path
  have hd_P4_Q2 : W.symm.p.support.tail.Disjoint B''.symm.p.support.tail := by
    have h := arc_reverse_tail_disjoint_HPath_tail B'' W.symm hdisj ⟨p1, rfl⟩ (by
      intro hEq
      have hidx := hcyc hEq
      have hp := congrArg (pos a) hidx
      rw [hp1_pos, pos_self] at hp
      omega)
    exact h.symm
  have hd_P4_Q3 : W.symm.p.support.tail.Disjoint segP1Y.support.tail :=
    HPath.tail_disjoint_of_tail_C W.symm hdisj hwC_P1Y hnot_P1Y_a
  -- Assemble chains `P : y → a` and `Q : a → y`.
  let P : Chain V G (cyc y) (cyc a) :=
    Chain.cons B.symm.p (Chain.cons Bplus.p
      (Chain.cons segYpL (Chain.cons W.symm.p (Chain.nil (G := G) (cyc a)))))
  have hPpath : P.AllPath :=
    ⟨B.isPath.reverse, Bplus.isPath, hsegYpL_path, (W.symm).isPath, trivial⟩
  have hPpair : P.PairTail :=
    chain4_pairTail B.symm.p Bplus.p segYpL W.symm.p
      hd_P1_P2 hd_P1_P3 hd_P1_P4 hd_P2_P3 hd_P2_P4 hd_P3_P4
  let Q : Chain V G (cyc a) (cyc y) :=
    Chain.cons segAUL (Chain.cons B''.symm.p
      (Chain.cons segP1Y (Chain.nil (G := G) (cyc y))))
  have hQpath : Q.AllPath :=
    ⟨hsegAUL_path, B''.isPath.reverse, hsegP1Y_path, trivial⟩
  have hQpair : Q.PairTail :=
    chain3_pairTail segAUL B''.symm.p segP1Y
      hd_Q1_Q2 hd_Q1_Q3 hd_Q2_Q3
  have hcross : ∀ u ∈ P.tails, ∀ v ∈ Q.tails, u.Disjoint v := by
    intro u hu v hv
    simp only [P, Q, Chain.tails, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl
    · exact hd_P1_Q1
    · exact hd_P1_Q2
    · exact hd_P1_Q3
    · exact hd_P2_Q1
    · exact hd_P2_Q2
    · exact hd_P2_Q3
    · exact hd_P3_Q1
    · exact hd_P3_Q2
    · exact hd_P3_Q3
    · exact hd_P4_Q1
    · exact hd_P4_Q2
    · exact hd_P4_Q3
  -- Start vertices are not in their own chain tails.
  have hy_not_tails : cyc y ∉ P.tails.flatten := by
    intro hm
    simp only [P, Chain.tails, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hm
    rcases hm with h1 | h2 | h3 | h4
    · exact start_not_mem_tail B.isPath.reverse h1
    · have heq : cyc y = cyc yp :=
        arc_Cmem_of_mem_tail Bplus ⟨yp, rfl⟩ h2 ⟨y, rfl⟩
      have hi := hcyc heq
      exact (cSucc_ne_self hL y) hi.symm
    · have hm' := (mem_YpL (t := y)).mp (by simpa [segYpL] using h3)
      omega
    · have heq : cyc y = cyc a :=
        HPath.Cmem_of_mem_tail W.symm hdisj h4 ⟨y, rfl⟩
      have hidx := hcyc heq
      have hp := congrArg (pos a) hidx
      rw [pos_self] at hp
      omega
  have ha_not_tails : cyc a ∉ Q.tails.flatten := by
    intro hm
    simp only [Q, Chain.tails, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hm
    rcases hm with h1 | h2 | h3
    · exact start_not_mem_tail hsegAUL_path h1
    · have heq : cyc a = cyc p1 :=
        arc_reverse_Cmem_of_mem_tail B'' ⟨p1, rfl⟩ h2 ⟨a, rfl⟩
      have hidx := hcyc heq
      have hp := congrArg (pos a) hidx
      rw [pos_self, hp1_pos] at hp
      omega
    · have hm' := (mem_P1Y (t := a)).mp (by simpa [segP1Y] using h3)
      have h0 : pos a a = 0 := pos_self a
      omega
  -- Length bounds and sum.
  have hPtot : P.totalLength =
      B.symm.p.length + Bplus.p.length + segYpL.length + W.symm.p.length := by
    simp [P, Chain.totalLength, Nat.add_assoc]
  have hQtot : Q.totalLength = segAUL.length + B''.symm.p.length + segP1Y.length := by
    simp [Q, Chain.totalLength, Nat.add_assoc]
  have hBrevlen : B.symm.p.length = B.p.length := Walk.length_reverse B.p
  have hB''revlen : B''.symm.p.length = B''.p.length := Walk.length_reverse B''.p
  have hWrevlen : W.symm.p.length = W.p.length := by
    dsimp only [HPath.symm]
    exact Walk.length_reverse W.p
  have hsegYpL_len : segYpL.length = pos a l - pos a yp := by
    dsimp only [segYpL]
    exact cycSegWalk_length_eq_pos_sub hc (base := a) hyp_le_l
  have hsegP1Y_len : segP1Y.length = pos a y - 2 := by
    dsimp only [segP1Y]
    rw [cycSegWalk_length_eq_pos_sub hc (base := a) hp1_le_y, hp1_pos]
  have hsegAUL_len : segAUL.length = L - pos a l - 1 := by
    dsimp only [segAUL]
    rw [Walk.length_reverse]
    by_cases hlast : ul = a
    · have hlast' : cSucc l = a := hlast
      have hpl : pos a l = L - 1 :=
        pos_eq_pred_of_cSucc_eq_base hL (base := a) (a := l) hlast'
      have hsub : pos a ul ≤ pos a a := by
        rw [hlast, pos_self]
      have hlen := cycSegWalk_length_eq_pos_sub hc (base := a) (u := ul) (v := a) hsub
      rw [hlen, pos_self]
      omega
    · have hposul := hposul_of_ne hlast
      have hgt : pos a a < pos a ul := by
        rw [pos_self, hposul]
        omega
      have hlen := cycSegWalk_length_eq_pos_wrap hc (base := a) (u := ul) (v := a) hgt
      rw [hlen, pos_self, hposul]
      omega
  have hlen : L < P.totalLength + Q.totalLength := by
    rw [hPtot, hQtot, hBrevlen, hB''revlen, hWrevlen,
      hsegYpL_len, hsegP1Y_len, hsegAUL_len, hyp_a_pos]
    omega
  have hlP : 1 < P.totalLength := by
    rw [hPtot, hBrevlen]
    omega
  have hlQ : 1 < Q.totalLength := by
    rw [hQtot, hB''revlen, hsegP1Y_len]
    omega
  exact Chain.false_of_two_chains hmax P Q hPpath hQpath hPpair hQpair
    hy_not_tails ha_not_tails hcross hlP hlQ hlen

/-- Ordered component of (12): in the ordered configuration, no attachment
successor other than `u_a` receives an arc from `p_1`. -/
lemma false_arc_p1_to_u_l {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' l : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hlt : pos c y < pos c y')
    (hy'_le : pos c y' ≤ fdist c c')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y'))
    (Bplus : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc y)))
    (hl : AttIdx G cyc H l) (hla : l ≠ a)
    (A : Arc G cyc H (cyc (cSucc (cSucc a))) (cyc (cSucc l))) : False := by
  rcases le_or_gt (pos a l) (pos a c) with hle | hgt
  · exact false_arc_p1_to_u_l_class1 hmax hconn hdisj hnext hcnext hca halpha
      hy2 hlt hy'_le B B' Bplus hl hla A hle
  · exact false_arc_p1_to_u_l_class2 hmax hconn hdisj hnext hcnext hca halpha
      hy2 hlt hy'_le B B' Bplus hl hla A hgt

/-- Ordered component of (12), in nonempty-arc form. -/
lemma not_nonempty_arc_p1_to_u_l {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' l : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hlt : pos c y < pos c y')
    (hy'_le : pos c y' ≤ fdist c c')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y'))
    (hl : AttIdx G cyc H l) (hla : l ≠ a) :
    ¬ Nonempty (Arc G cyc H (cyc (cSucc (cSucc a))) (cyc (cSucc l))) := by
  intro hA
  obtain ⟨A⟩ := hA
  obtain ⟨Bplus⟩ := exists_arc_u_a_to_succ hmax hconn hdisj hnext hcnext hca halpha
    hy2 hlt hy'_le B B'
  exact false_arc_p1_to_u_l hmax hconn hdisj hnext hcnext hca halpha
    hy2 hlt hy'_le B B' Bplus hl hla A

/-- Class 1 of (11): if the attachment `l` with `q ~ u_l` lies at or before
`c` in cyclic order from `a`, then the `q`-configuration yields a longer cycle. -/
lemma false_adj_q_to_u_l_class1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' l q : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hlt : pos c y < pos c y')
    (hy'_le : pos c y' ≤ fdist c c')
    (hne_succ : y' ≠ cSucc y)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (hl : AttIdx G cyc H l) (hla : l ≠ a)
    (hq_p : pos a (cSucc (cSucc a)) ≤ pos a q)
    (hq_w : pos a q ≤ pos a (cPred b))
    (hq_gt_p : pos a (cSucc (cSucc a)) < pos a q)
    (hq_min : ∀ s : Fin L, pos a (cSucc (cSucc a)) ≤ pos a s →
      pos a s < pos a q → G.Adj (cyc s) (cyc (cSucc y)))
    (hq_adj : G.Adj (cyc q) (cyc (cSucc l)))
    (hclass : pos a l ≤ pos a c) : False := by
  classical
  let hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let p1 : Fin L := cSucc (cSucc a)
  let ul : Fin L := cSucc l
  let yp : Fin L := cSucc y
  let qprev : Fin L := cPred q
  have hD2 : 2 ≤ fdist a b := hnext.fdist_ge_two hmax hconn hdisj
  have hDlt : fdist a b < L := fdist_lt a b
  have hDle_c : fdist a b ≤ pos a c := by
    simpa [pos] using hnext.min hcnext.att_a hca
  have hDle_l : fdist a b ≤ pos a l := by
    simpa [pos] using hnext.min hl hla
  have hy_lt_d : pos c y < fdist c c' := by omega
  have hua1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hp1_pos : pos a p1 = 2 := by
    have hltL : pos a (cSucc a) + 1 < L := by omega
    have h := pos_cSucc_of_lt hL (base := a) (t := cSucc a) hltL
    dsimp only [p1]
    omega
  have hp_w1 : pos a (cPred b) = fdist a b - 1 := by
    have h := pos_cPred_of_ne (base := a) (a := b) hnext.ne
    simpa [pos] using h
  have hmin_c : fdist c c' ≤ fdist c a := hcnext.min hnext.att_a (Ne.symm hca)
  have hQ_gt : 2 < pos a q := by
    have h : pos a p1 < pos a q := by simpa [p1] using hq_gt_p
    omega
  have hQ_le_Dsub : pos a q ≤ pos a (cPred b) := by simpa [p1] using hq_w
  have hQ_le_l : pos a q ≤ pos a l := by
    rw [hp_w1] at hQ_le_Dsub
    omega
  have hQ_lt_l : pos a q < pos a l := by omega
  have hq_ne_a : q ≠ a := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [pos_self] at hp
    omega
  have hqm_pos : pos a qprev = pos a q - 1 := by
    have h := pos_cPred_of_ne (base := a) (a := q) (Ne.symm hq_ne_a)
    simpa [pos, qprev] using h
  have hqm_ge_p : pos a p1 ≤ pos a qprev := by omega
  have hqm_lt_q : pos a qprev < pos a q := by omega
  have hqm_adj : G.Adj (cyc qprev) (cyc yp) := by
    have h := hq_min qprev (by simpa [p1] using hqm_ge_p) (by simpa [qprev] using hqm_lt_q)
    simpa [yp] using h
  have hLc_le : pos a c ≤ L - 2 := by
    have hsum := fdist_add_fdist_eq (i := c) (j := a) hca
    have hfa : fdist c a = L - pos a c := by
      have : fdist a c = pos a c := rfl
      omega
    have hdc := hcnext.fdist_ge_two hmax hconn hdisj
    have hcpos : 0 < pos a c := by
      have : 0 < fdist a c := fdist_pos_of_ne (Ne.symm hca)
      exact this
    omega
  have hLl_le : pos a l ≤ L - 2 := le_trans hclass hLc_le
  have hul_pos : pos a ul = pos a l + 1 := by
    have hltL : pos a l + 1 < L := by omega
    have h := pos_cSucc_of_lt hL (base := a) (t := l) hltL
    simpa [ul] using h
  have hul_gt_l : pos a l < pos a ul := by omega
  have hy_pos_add : pos a y = pos a c + pos c y := by
    apply pos_add_of_sum_lt
    have hfa : fdist c a = L - pos a c := by
      have hsum := fdist_add_fdist_eq (i := c) (j := a) hca
      have : fdist a c = pos a c := rfl
      omega
    have hmin_c : fdist c c' ≤ fdist c a := hcnext.min hnext.att_a (Ne.symm hca)
    omega
  have hyplus_pos_c : pos c yp = pos c y + 1 := by
    dsimp only [yp]
    apply pos_cSucc_of_lt hL (base := c) (t := y)
    have hdlt : fdist c c' < L := fdist_lt c c'
    omega
  have hcyp_lt_y' : pos c yp < pos c y' := by
    have hle : pos c yp ≤ pos c y' := by omega
    rcases lt_or_eq_of_le hle with hlt' | heq
    · exact hlt'
    · exfalso
      have hidx : yp = y' := pos_injective c heq
      exact hne_succ (by simpa [yp] using hidx.symm)
  have hyp_ne_a : yp ≠ a := by
    intro hEq
    have hpa : pos c yp = fdist c a := by
      have := congrArg (pos c) hEq
      simpa [pos] using this
    have hle_y'2 : pos c y' ≤ fdist c c' := by simpa [pos] using hy'_le
    have : pos c yp < fdist c a := by
      have h1 := hcyp_lt_y'
      have h2 : pos c y' < fdist c a := by
        have h3 : fdist c c' ≤ fdist c a := hmin_c
        omega
      omega
    omega
  have hyp_a_pos : pos a yp = pos a y + 1 := by
    have hne : cSucc y ≠ a := hyp_ne_a
    have h := pos_cSucc_of_ne (base := a) (a := y) hne
    simpa [yp] using h
  have hsum_lt_yp : pos a c + pos c yp < L := by
    have hfa : fdist c a = L - pos a c := by
      have hsum := fdist_add_fdist_eq (i := c) (j := a) hca
      have : fdist a c = pos a c := rfl
      omega
    have hle_d : pos c yp < fdist c c' := by
      have h1 := hcyp_lt_y'
      have h2 : pos c y' ≤ fdist c c' := by simpa [pos] using hy'_le
      omega
    have h3 : fdist c c' ≤ fdist c a := hmin_c
    omega
  have hcyp_a_eq : pos a yp = pos a c + pos c yp := pos_add_of_sum_lt hsum_lt_yp
  have hM_le_C : pos a l ≤ pos a c := hclass
  have hC_lt_Y : pos a c < pos a y := by
    rw [hy_pos_add]
    omega
  have hul_le_Y : pos a ul ≤ pos a y := by
    rw [hy_pos_add]
    omega
  have hul_lt_Y : pos a ul < pos a y := by omega
  have hM_lt_Y : pos a l < pos a y := by omega
  have hQ_lt_Y : pos a q < pos a y := by omega
  have hqm_lt_Y : pos a qprev < pos a y := by omega
  have hY_lt_Yp : pos a y < pos a yp := by omega
  have hYp_pos : pos a yp = pos a y + 1 := hyp_a_pos
  have hYp_gt_a : pos a a < pos a yp := by
    rw [pos_self]
    omega
  have hM_lt_Yp : pos a l < pos a yp := by omega
  have hul_lt_Yp : pos a ul < pos a yp := by omega
  have hQ_lt_Yp : pos a q < pos a yp := by omega
  -- A path through `H` between `a` and `l`.
  obtain ⟨W, zW, hzW, hzWa, hzWl, hzWH⟩ :=
    exists_HPath hcyc hconn hdisj hnext.att_a hl (Ne.symm hla)
  -- Segments and edge-arcs.
  let segLQ : G.Walk (cyc l) (cyc q) := (cycSegWalk hc q l).reverse
  let segULY : G.Walk (cyc ul) (cyc y) := cycSegWalk hc ul y
  let segU1QM : G.Walk (cyc (cSucc a)) (cyc qprev) := cycSegWalk hc (cSucc a) qprev
  let segYPA : G.Walk (cyc yp) (cyc a) := cycSegWalk hc yp a
  let edgeQ : Arc G cyc H (cyc q) (cyc ul) := Arc.of_adj hq_adj
  let edgeP : Arc G cyc H (cyc qprev) (cyc yp) := Arc.of_adj hqm_adj
  have hsegLQ_path : segLQ.IsPath := (cycSegWalk_isPath hc q l).reverse
  have hsegULY_path : segULY.IsPath := cycSegWalk_isPath hc ul y
  have hsegU1QM_path : segU1QM.IsPath := cycSegWalk_isPath hc (cSucc a) qprev
  have hsegYPA_path : segYPA.IsPath := cycSegWalk_isPath hc yp a
  -- Tail-membership descriptions.
  have mem_LQ : ∀ {t : Fin L},
      cyc t ∈ segLQ.support.tail ↔ pos a q ≤ pos a t ∧ pos a t < pos a l := by
    intro t
    have h := mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) (u := q) (v := l)
      (t := t) hQ_le_l
    simpa [segLQ] using h
  have mem_ULY : ∀ {t : Fin L},
      cyc t ∈ segULY.support.tail ↔ pos a ul < pos a t ∧ pos a t ≤ pos a y := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := ul) (v := y)
      (t := t) hul_le_Y
    simpa [segULY] using h
  have mem_U1QM : ∀ {t : Fin L},
      cyc t ∈ segU1QM.support.tail ↔ pos a (cSucc a) < pos a t ∧
        pos a t ≤ pos a qprev := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := cSucc a) (v := qprev)
      (t := t) (by omega)
    simpa [segU1QM] using h
  have mem_YPA : ∀ {t : Fin L},
      cyc t ∈ segYPA.support.tail ↔ pos a yp < pos a t ∨ pos a t ≤ pos a a := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_gt hc (base := a) (u := yp) (v := a)
      (t := t) (by rw [pos_self]; omega)
    simpa [segYPA] using h
  -- Pure-cycle tail facts.
  have hwC_LQ : ∀ z ∈ segLQ.support.tail, Cmem cyc z := by
    intro z hz
    have hz' : z ∈ (cycSegWalk hc q l).reverse.support.tail := by simpa [segLQ] using hz
    exact cycSegWalk_reverse_tail_mem_Cmem hc q l hz'
  have hwC_ULY : ∀ z ∈ segULY.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc ul y (by simpa [segULY] using hz)
  have hwC_U1QM : ∀ z ∈ segU1QM.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc (cSucc a) qprev (by simpa [segU1QM] using hz)
  have hwC_YPA : ∀ z ∈ segYPA.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc yp a (by simpa [segYPA] using hz)
  have hwC_edgeP : ∀ z ∈ edgeP.p.support.tail, Cmem cyc z := by
    intro z hz
    rw [show edgeP.p.support.tail = (Arc.of_adj (G := G) (cyc := cyc) (H := H) hqm_adj).p.support.tail by rfl] at hz
    rw [mem_tail_arc_of_adj] at hz
    subst z
    exact ⟨yp, rfl⟩
  -- Exclusion facts for specific cycle endpoints in tails.
  have hnot_l_LQ : cyc l ∉ segLQ.support.tail := by
    intro hz
    have hm := (mem_LQ (t := l)).mp hz
    omega
  have hnot_l_ULY : cyc l ∉ segULY.support.tail := by
    intro hz
    have hm := (mem_ULY (t := l)).mp hz
    omega
  have hnot_l_U1QM : cyc l ∉ segU1QM.support.tail := by
    intro hz
    have hm := (mem_U1QM (t := l)).mp hz
    omega
  have hnot_l_YPA : cyc l ∉ segYPA.support.tail := by
    intro hz
    have hm := (mem_YPA (t := l)).mp hz
    have h0 : pos a a = 0 := pos_self a
    omega
  have hnot_u1_LQ : cyc (cSucc a) ∉ segLQ.support.tail := by
    intro hz
    have hm := (mem_LQ (t := cSucc a)).mp hz
    omega
  have hnot_u1_ULY : cyc (cSucc a) ∉ segULY.support.tail := by
    intro hz
    have hm := (mem_ULY (t := cSucc a)).mp hz
    omega
  have hnot_u1_U1QM : cyc (cSucc a) ∉ segU1QM.support.tail := by
    intro hz
    have hm := (mem_U1QM (t := cSucc a)).mp hz
    omega
  have hnot_u1_YPA : cyc (cSucc a) ∉ segYPA.support.tail := by
    intro hz
    have hm := (mem_YPA (t := cSucc a)).mp hz
    have h0 : pos a a = 0 := pos_self a
    omega
  have hnot_u1_edgeQ : cyc (cSucc a) ∉ edgeQ.p.support.tail := by
    intro hz
    have hz' : cyc (cSucc a) ∈ (Arc.of_adj (G := G) (cyc := cyc) (H := H) hq_adj).p.support.tail := by
      simpa [edgeQ] using hz
    rw [mem_tail_arc_of_adj] at hz'
    have hp := congrArg (pos a) (hcyc hz')
    rw [hua1, hul_pos] at hp
    omega
  have hnot_u1_edgeP : cyc (cSucc a) ∉ edgeP.p.support.tail := by
    intro hz
    rw [show edgeP.p = (Arc.of_adj (G := G) (cyc := cyc) (H := H) hqm_adj).p from rfl] at hz
    rw [mem_tail_arc_of_adj] at hz
    have hp := congrArg (pos a) (hcyc hz)
    rw [hua1] at hp
    omega
  have hnot_ul_LQ : cyc ul ∉ segLQ.support.tail := by
    intro hz
    have hm := (mem_LQ (t := ul)).mp hz
    omega
  have hnot_ul_ULY : cyc ul ∉ segULY.support.tail := by
    simpa [segULY] using start_not_mem_tail hsegULY_path
  have hnot_ul_U1QM : cyc ul ∉ segU1QM.support.tail := by
    intro hz
    have hm := (mem_U1QM (t := ul)).mp hz
    omega
  have hnot_ul_YPA : cyc ul ∉ segYPA.support.tail := by
    intro hz
    have hm := (mem_YPA (t := ul)).mp hz
    have h0 : pos a a = 0 := pos_self a
    omega
  have hnot_ul_edgeP : cyc ul ∉ edgeP.p.support.tail := by
    intro hz
    rw [show edgeP.p = (Arc.of_adj (G := G) (cyc := cyc) (H := H) hqm_adj).p from rfl] at hz
    rw [mem_tail_arc_of_adj] at hz
    have hp := congrArg (pos a) (hcyc hz)
    rw [hul_pos] at hp
    omega
  have hnot_yp_LQ : cyc yp ∉ segLQ.support.tail := by
    intro hz
    have hm := (mem_LQ (t := yp)).mp hz
    omega
  have hnot_yp_ULY : cyc yp ∉ segULY.support.tail := by
    intro hz
    have hm := (mem_ULY (t := yp)).mp hz
    omega
  have hnot_yp_U1QM : cyc yp ∉ segU1QM.support.tail := by
    intro hz
    have hm := (mem_U1QM (t := yp)).mp hz
    omega
  have hnot_yp_YPA : cyc yp ∉ segYPA.support.tail := by
    simpa [segYPA] using start_not_mem_tail hsegYPA_path
  -- Disjointness inside P = [W, segLQ, edgeQ, segULY].
  have hd_W_LQ : W.p.support.tail.Disjoint segLQ.support.tail :=
    HPath.tail_disjoint_of_tail_C W hdisj hwC_LQ hnot_l_LQ
  have hd_W_edgeQ : W.p.support.tail.Disjoint edgeQ.p.support.tail := by
    have hne : cyc ul ≠ cyc l := by
      intro hEq
      have hi := hcyc hEq
      have hp := congrArg (pos a) hi
      rw [hul_pos] at hp
      omega
    have h := arc_tail_disjoint_HPath_tail edgeQ W hdisj hne
    exact h.symm
  have hd_W_ULY : W.p.support.tail.Disjoint segULY.support.tail :=
    HPath.tail_disjoint_of_tail_C W hdisj hwC_ULY hnot_l_ULY
  have hd_LQ_edgeQ : segLQ.support.tail.Disjoint edgeQ.p.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edgeQ ⟨ul, rfl⟩ hwC_LQ hnot_ul_LQ
    exact h.symm
  have hd_LQ_ULY : segLQ.support.tail.Disjoint segULY.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have h1 : z ∈ (cycSegWalk hc q l).reverse.support.tail := by simpa [segLQ] using hz1
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc q l h1
    have hm1 := (mem_LQ (t := t)).mp (by simpa [segLQ] using hz1)
    have hm2 := (mem_ULY (t := t)).mp (by simpa [segULY] using hz2)
    omega
  have hd_edgeQ_ULY : edgeQ.p.support.tail.Disjoint segULY.support.tail :=
    arc_tail_disjoint_of_tail_C edgeQ ⟨ul, rfl⟩ hwC_ULY hnot_ul_ULY
  -- Disjointness inside Q = [B.symm, segU1QM, edgeP, segYPA].
  have hd_Bsymm_U1QM : B.p.reverse.support.tail.Disjoint segU1QM.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_U1QM hnot_u1_U1QM
  have hd_Bsymm_edgeP : B.p.reverse.support.tail.Disjoint edgeP.p.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_edgeP hnot_u1_edgeP
  have hd_Bsymm_YPA : B.p.reverse.support.tail.Disjoint segYPA.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_YPA hnot_u1_YPA
  have hd_U1QM_edgeP : segU1QM.support.tail.Disjoint edgeP.p.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edgeP ⟨yp, rfl⟩ hwC_U1QM hnot_yp_U1QM
    exact h.symm
  have hd_U1QM_YPA : segU1QM.support.tail.Disjoint segYPA.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have h1 : z ∈ (cycSegWalk hc (cSucc a) qprev).support.tail := by simpa [segU1QM] using hz1
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc (cSucc a) qprev h1
    have hm1 := (mem_U1QM (t := t)).mp (by simpa [segU1QM] using hz1)
    have hm2 := (mem_YPA (t := t)).mp (by simpa [segYPA] using hz2)
    have h0 : pos a a = 0 := pos_self a
    omega
  have hd_edgeP_YPA : edgeP.p.support.tail.Disjoint segYPA.support.tail :=
    arc_tail_disjoint_of_tail_C edgeP ⟨yp, rfl⟩ hwC_YPA hnot_yp_YPA
  -- Cross disjointness P vs Q.
  have hd_W_Bsymm : W.p.support.tail.Disjoint B.p.reverse.support.tail := by
    have hne : cyc (cSucc a) ≠ cyc l := by
      intro hEq
      have hi := hcyc hEq
      have hp := congrArg (pos a) hi
      rw [hua1] at hp
      omega
    have h := arc_reverse_tail_disjoint_HPath_tail B W hdisj ⟨cSucc a, rfl⟩ hne
    exact h.symm
  have hd_W_U1QM : W.p.support.tail.Disjoint segU1QM.support.tail :=
    HPath.tail_disjoint_of_tail_C W hdisj hwC_U1QM hnot_l_U1QM
  have hd_W_edgeP : W.p.support.tail.Disjoint edgeP.p.support.tail := by
    have hne : cyc yp ≠ cyc l := by
      intro hEq
      have hi := hcyc hEq
      have hp := congrArg (pos a) hi
      omega
    have h := arc_tail_disjoint_HPath_tail edgeP W hdisj hne
    exact h.symm
  have hd_W_YPA : W.p.support.tail.Disjoint segYPA.support.tail :=
    HPath.tail_disjoint_of_tail_C W hdisj hwC_YPA hnot_l_YPA
  have hd_LQ_Bsymm : segLQ.support.tail.Disjoint B.p.reverse.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_LQ hnot_u1_LQ
    exact h.symm
  have hd_LQ_U1QM : segLQ.support.tail.Disjoint segU1QM.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have h1 : z ∈ (cycSegWalk hc q l).reverse.support.tail := by simpa [segLQ] using hz1
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc q l h1
    have hm1 := (mem_LQ (t := t)).mp (by simpa [segLQ] using hz1)
    have hm2 := (mem_U1QM (t := t)).mp (by simpa [segU1QM] using hz2)
    omega
  have hd_LQ_edgeP : segLQ.support.tail.Disjoint edgeP.p.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edgeP ⟨yp, rfl⟩ hwC_LQ hnot_yp_LQ
    exact h.symm
  have hd_LQ_YPA : segLQ.support.tail.Disjoint segYPA.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have h1 : z ∈ (cycSegWalk hc q l).reverse.support.tail := by simpa [segLQ] using hz1
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc q l h1
    have hm1 := (mem_LQ (t := t)).mp (by simpa [segLQ] using hz1)
    have hm2 := (mem_YPA (t := t)).mp (by simpa [segYPA] using hz2)
    have h0 : pos a a = 0 := pos_self a
    omega
  have hd_edgeQ_Bsymm : edgeQ.p.support.tail.Disjoint B.p.reverse.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩
      (by
        intro z hz
        have hz' : z ∈ edgeQ.p.support.tail := by simpa [edgeQ] using hz
        rw [show edgeQ.p = (Arc.of_adj (G := G) (cyc := cyc) (H := H) hq_adj).p from rfl] at hz'
        rw [mem_tail_arc_of_adj] at hz'
        subst z
        exact ⟨ul, rfl⟩)
      hnot_u1_edgeQ
    exact h.symm
  have hd_edgeQ_U1QM : edgeQ.p.support.tail.Disjoint segU1QM.support.tail :=
    arc_tail_disjoint_of_tail_C edgeQ ⟨ul, rfl⟩ hwC_U1QM hnot_ul_U1QM
  have hd_edgeQ_edgeP : edgeQ.p.support.tail.Disjoint edgeP.p.support.tail :=
    arc_tail_disjoint_of_tail_C edgeQ ⟨ul, rfl⟩ hwC_edgeP hnot_ul_edgeP
  have hd_edgeQ_YPA : edgeQ.p.support.tail.Disjoint segYPA.support.tail :=
    arc_tail_disjoint_of_tail_C edgeQ ⟨ul, rfl⟩ hwC_YPA hnot_ul_YPA
  have hd_ULY_Bsymm : segULY.support.tail.Disjoint B.p.reverse.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_ULY hnot_u1_ULY
    exact h.symm
  have hd_ULY_U1QM : segULY.support.tail.Disjoint segU1QM.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have h1 : z ∈ (cycSegWalk hc ul y).support.tail := by simpa [segULY] using hz1
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc ul y h1
    have hm1 := (mem_ULY (t := t)).mp (by simpa [segULY] using hz1)
    have hm2 := (mem_U1QM (t := t)).mp (by simpa [segU1QM] using hz2)
    omega
  have hd_ULY_edgeP : segULY.support.tail.Disjoint edgeP.p.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edgeP ⟨yp, rfl⟩ hwC_ULY hnot_yp_ULY
    exact h.symm
  have hd_ULY_YPA : segULY.support.tail.Disjoint segYPA.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have h1 : z ∈ (cycSegWalk hc ul y).support.tail := by simpa [segULY] using hz1
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc ul y h1
    have hm1 := (mem_ULY (t := t)).mp (by simpa [segULY] using hz1)
    have hm2 := (mem_YPA (t := t)).mp (by simpa [segYPA] using hz2)
    have h0 : pos a a = 0 := pos_self a
    omega
  -- Assemble the two chains.
  let P : Chain V G (cyc a) (cyc y) :=
    Chain.cons W.p (Chain.cons segLQ (Chain.cons edgeQ.p
      (Chain.cons segULY (Chain.nil (G := G) (cyc y)))))
  have hPpath : P.AllPath :=
    ⟨W.isPath, hsegLQ_path, edgeQ.isPath, hsegULY_path, trivial⟩
  have hPpair : P.PairTail :=
    chain4_pairTail W.p segLQ edgeQ.p segULY
      hd_W_LQ hd_W_edgeQ hd_W_ULY
      hd_LQ_edgeQ hd_LQ_ULY hd_edgeQ_ULY
  let Q : Chain V G (cyc y) (cyc a) :=
    Chain.cons B.symm.p (Chain.cons segU1QM (Chain.cons edgeP.p
      (Chain.cons segYPA (Chain.nil (G := G) (cyc a)))))
  have hQpath : Q.AllPath :=
    ⟨B.isPath.reverse, hsegU1QM_path, edgeP.isPath, hsegYPA_path, trivial⟩
  have hQpair : Q.PairTail :=
    chain4_pairTail B.symm.p segU1QM edgeP.p segYPA
      hd_Bsymm_U1QM hd_Bsymm_edgeP hd_Bsymm_YPA
      hd_U1QM_edgeP hd_U1QM_YPA hd_edgeP_YPA
  have hcross : ∀ u ∈ P.tails, ∀ v ∈ Q.tails, u.Disjoint v := by
    intro u hu v hv
    simp only [P, Q, Chain.tails, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl
    · exact hd_W_Bsymm
    · exact hd_W_U1QM
    · exact hd_W_edgeP
    · exact hd_W_YPA
    · exact hd_LQ_Bsymm
    · exact hd_LQ_U1QM
    · exact hd_LQ_edgeP
    · exact hd_LQ_YPA
    · exact hd_edgeQ_Bsymm
    · exact hd_edgeQ_U1QM
    · exact hd_edgeQ_edgeP
    · exact hd_edgeQ_YPA
    · exact hd_ULY_Bsymm
    · exact hd_ULY_U1QM
    · exact hd_ULY_edgeP
    · exact hd_ULY_YPA
  -- Start vertices are not in their own chains.
  have ha_not_tails : cyc a ∉ P.tails.flatten := by
    intro hm
    simp only [P, Chain.tails, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hm
    rcases hm with h1 | h2 | h3 | h4
    · exact start_not_mem_tail W.isPath h1
    · have hm1 := (mem_LQ (t := a)).mp (by simpa [segLQ] using h2)
      have h0 : pos a a = 0 := pos_self a
      omega
    · have hz' : cyc a ∈ edgeQ.p.support.tail := by simpa [edgeQ] using h3
      rw [show edgeQ.p = (Arc.of_adj (G := G) (cyc := cyc) (H := H) hq_adj).p from rfl] at hz'
      rw [mem_tail_arc_of_adj] at hz'
      have hidx := hcyc hz'
      have hp := congrArg (pos a) hidx
      rw [pos_self, hul_pos] at hp
      omega
    · have hm1 := (mem_ULY (t := a)).mp (by simpa [segULY] using h4)
      have h0 : pos a a = 0 := pos_self a
      omega
  have hy_not_tails : cyc y ∉ Q.tails.flatten := by
    intro hm
    simp only [Q, Chain.tails, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hm
    rcases hm with h1 | h2 | h3 | h4
    · exact start_not_mem_tail B.isPath.reverse h1
    · have hm1 := (mem_U1QM (t := y)).mp (by simpa [segU1QM] using h2)
      omega
    · have hz' : cyc y ∈ edgeP.p.support.tail := by simpa [edgeP] using h3
      rw [show edgeP.p = (Arc.of_adj (G := G) (cyc := cyc) (H := H) hqm_adj).p from rfl] at hz'
      rw [mem_tail_arc_of_adj] at hz'
      have hidx := hcyc hz'
      have hp := congrArg (pos a) hidx
      omega
    · have hm1 := (mem_YPA (t := y)).mp (by simpa [segYPA] using h4)
      have h0 : pos a a = 0 := pos_self a
      omega
  -- Length computation.
  have hPtot : P.totalLength = W.p.length + segLQ.length + edgeQ.p.length + segULY.length := by
    simp [P, Chain.totalLength, Nat.add_assoc]
  have hQtot : Q.totalLength = B.symm.p.length + segU1QM.length + edgeP.p.length + segYPA.length := by
    simp [Q, Chain.totalLength, Nat.add_assoc]
  have hLQ_len : segLQ.length = pos a l - pos a q := by
    dsimp only [segLQ]
    rw [Walk.length_reverse, cycSegWalk_length_eq_pos_sub hc hQ_le_l]
  have hULY_len : segULY.length = pos a y - pos a ul := by
    dsimp only [segULY]
    exact cycSegWalk_length_eq_pos_sub hc hul_le_Y
  have h_le_u1_qm : pos a (cSucc a) ≤ pos a qprev := by
    have h := hqm_ge_p
    have hp2 := hp1_pos
    omega
  have hU1QM_len : segU1QM.length = pos a qprev - 1 := by
    dsimp only [segU1QM]
    rw [cycSegWalk_length_eq_pos_sub hc h_le_u1_qm, hua1]
  have hYPA_len : segYPA.length = L - pos a yp := by
    dsimp only [segYPA]
    have hgt : pos a a < pos a yp := by rw [pos_self]; omega
    have hlen := cycSegWalk_length_eq_pos_wrap hc (base := a) (u := yp) (v := a) hgt
    rw [hlen, pos_self]
    omega
  have hEdgeQ_len : edgeQ.p.length = 1 := rfl
  have hEdgeP_len : edgeP.p.length = 1 := rfl
  have hBrevlen : B.symm.p.length = B.p.length := Walk.length_reverse B.p
  have hWlen : 2 ≤ W.p.length := W.length_ge_two hzW hzWa hzWl
  have hBlen : 1 ≤ B.p.length := by
    apply isPath_one_le_length_of_ne B.isPath
    intro hEq
    have hidx := hcyc hEq
    have hp := congrArg (pos a) hidx
    rw [hua1] at hp
    have hY3 : 2 ≤ pos a y := by
      rw [hy_pos_add]
      omega
    omega
  have hlen : L < P.totalLength + Q.totalLength := by
    rw [hPtot, hQtot, hLQ_len, hULY_len, hU1QM_len, hYPA_len, hBrevlen,
      hEdgeQ_len, hEdgeP_len, hul_pos, hqm_pos, hYp_pos]
    omega
  have hlP : 1 < P.totalLength := by
    rw [hPtot, hLQ_len, hULY_len, hEdgeQ_len, hul_pos]; omega
  have hlQ : 1 < Q.totalLength := by
    rw [hQtot, hU1QM_len, hYPA_len, hBrevlen, hEdgeP_len, hqm_pos, hYp_pos]; omega
  exact Chain.false_of_two_chains hmax P Q hPpath hQpath hPpair hQpair
    ha_not_tails hy_not_tails hcross hlP hlQ hlen

/-- Class 2 of (11): if the attachment `l` with `q ~ u_l` lies after `c` in
cyclic order from `a`, then the same `q`-configuration yields a longer cycle. -/
lemma false_adj_q_to_u_l_class2 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' l q : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hlt : pos c y < pos c y')
    (hy'_le : pos c y' ≤ fdist c c')
    (hne_succ : y' ≠ cSucc y)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (hl : AttIdx G cyc H l) (hla : l ≠ a)
    (hq_p : pos a (cSucc (cSucc a)) ≤ pos a q)
    (hq_w : pos a q ≤ pos a (cPred b))
    (hq_gt_p : pos a (cSucc (cSucc a)) < pos a q)
    (hq_min : ∀ s : Fin L, pos a (cSucc (cSucc a)) ≤ pos a s →
      pos a s < pos a q → G.Adj (cyc s) (cyc (cSucc y)))
    (hq_adj : G.Adj (cyc q) (cyc (cSucc l)))
    (hclass : pos a c < pos a l) : False := by
  classical
  let hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let p1 : Fin L := cSucc (cSucc a)
  let ul : Fin L := cSucc l
  let yp : Fin L := cSucc y
  let qprev : Fin L := cPred q
  have hD2 : 2 ≤ fdist a b := hnext.fdist_ge_two hmax hconn hdisj
  have hDlt : fdist a b < L := fdist_lt a b
  have hDle_c : fdist a b ≤ pos a c := by
    simpa [pos] using hnext.min hcnext.att_a hca
  have hDle_l : fdist a b ≤ pos a l := by
    simpa [pos] using hnext.min hl hla
  have hy_lt_d : pos c y < fdist c c' := by omega
  have hua1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hp1_pos : pos a p1 = 2 := by
    have hltL : pos a (cSucc a) + 1 < L := by omega
    have h := pos_cSucc_of_lt hL (base := a) (t := cSucc a) hltL
    dsimp only [p1]
    omega
  have hp_w1 : pos a (cPred b) = fdist a b - 1 := by
    have h := pos_cPred_of_ne (base := a) (a := b) hnext.ne
    simpa [pos] using h
  have hmin_c : fdist c c' ≤ fdist c a := hcnext.min hnext.att_a (Ne.symm hca)
  have hQ_gt : 2 < pos a q := by
    have h : pos a p1 < pos a q := by simpa [p1] using hq_gt_p
    omega
  have hQ_le_Dsub : pos a q ≤ pos a (cPred b) := by simpa [p1] using hq_w
  have hQ_le_l : pos a q ≤ pos a l := by
    rw [hp_w1] at hQ_le_Dsub
    omega
  have hQ_lt_l : pos a q < pos a l := by omega
  have hq_ne_a : q ≠ a := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [pos_self] at hp
    omega
  have hqm_pos : pos a qprev = pos a q - 1 := by
    have h := pos_cPred_of_ne (base := a) (a := q) (Ne.symm hq_ne_a)
    simpa [pos, qprev] using h
  have hqm_ge_p : pos a p1 ≤ pos a qprev := by omega
  have hqm_lt_q : pos a qprev < pos a q := by omega
  have hqm_adj : G.Adj (cyc qprev) (cyc yp) := by
    have h := hq_min qprev (by simpa [p1] using hqm_ge_p) (by simpa [qprev] using hqm_lt_q)
    simpa [yp] using h
  have hLc_le : pos a c ≤ L - 2 := by
    have hsum := fdist_add_fdist_eq (i := c) (j := a) hca
    have hfa : fdist c a = L - pos a c := by
      have : fdist a c = pos a c := rfl
      omega
    have hdc := hcnext.fdist_ge_two hmax hconn hdisj
    have hcpos : 0 < pos a c := by
      have : 0 < fdist a c := fdist_pos_of_ne (Ne.symm hca)
      exact this
    omega
  have hy_pos_add : pos a y = pos a c + pos c y := by
    apply pos_add_of_sum_lt
    have hfa : fdist c a = L - pos a c := by
      have hsum := fdist_add_fdist_eq (i := c) (j := a) hca
      have : fdist a c = pos a c := rfl
      omega
    omega
  have hcy_pos : 3 ≤ pos a y := by omega
  have hlc_ne : l ≠ c := by
    intro hEq
    rw [hEq] at hclass
    exact lt_irrefl _ hclass
  have hfdl : fdist c l = pos a l - pos a c :=
    fdist_eq_sub_of_pos_le a c l hclass.le
  have hdl : fdist c c' ≤ fdist c l := hcnext.min hl hlc_ne
  have hcy_lt_fdl : pos c y < fdist c l := by omega
  have hylt : pos a y < pos a l := by
    rw [hy_pos_add]
    omega
  have hyplus_pos_c : pos c yp = pos c y + 1 := by
    dsimp only [yp]
    apply pos_cSucc_of_lt hL (base := c) (t := y)
    have hdlt : fdist c c' < L := fdist_lt c c'
    omega
  have hcyp_lt_y' : pos c yp < pos c y' := by
    have hle : pos c yp ≤ pos c y' := by omega
    rcases lt_or_eq_of_le hle with hlt' | heq
    · exact hlt'
    · exfalso
      have hidx : yp = y' := pos_injective c heq
      exact hne_succ (by simpa [yp] using hidx.symm)
  have hy'_fd_le : pos c y' ≤ fdist c c' := by simpa [pos] using hy'_le
  have hcyp_lt_fdl : pos c yp < fdist c l := by omega
  have hyp_ne_a : yp ≠ a := by
    intro hEq
    have hpa : pos c yp = fdist c a := by
      have := congrArg (pos c) hEq
      simpa [pos] using this
    have h2 : pos c y' < fdist c a := by
      have h3 : fdist c c' ≤ fdist c a := hmin_c
      omega
    omega
  have hyp_a_pos : pos a yp = pos a y + 1 := by
    have hne : cSucc y ≠ a := hyp_ne_a
    have h := pos_cSucc_of_ne (base := a) (a := y) hne
    simpa [yp] using h
  have hsum_lt_yp : pos a c + pos c yp < L := by
    have hsum := fdist_add_fdist_eq (i := c) (j := c') hcnext.ne
    have hfa : fdist c a = L - pos a c := by
      have hsum2 := fdist_add_fdist_eq (i := c) (j := a) hca
      have : fdist a c = pos a c := rfl
      omega
    have hpos_l : pos a c + fdist c l = pos a l := by
      have := fdist_eq_sub_of_pos_le a c l hclass.le
      omega
    have hLposl : pos a l < L := pos_lt a l
    omega
  have hcyp_a_eq : pos a yp = pos a c + pos c yp := pos_add_of_sum_lt hsum_lt_yp
  have hyp_lt_l : pos a yp < pos a l := by
    rw [hcyp_a_eq]
    have hpos_l : pos a c + fdist c l = pos a l := by
      have := fdist_eq_sub_of_pos_le a c l hclass.le
      omega
    omega
  have hC_lt_Y : pos a c < pos a y := by
    rw [hy_pos_add]
    omega
  have hQ_lt_Y : pos a q < pos a y := by
    have hDle : fdist a b ≤ pos a c := hDle_c
    omega
  have hY_lt_Yp : pos a y < pos a yp := by omega
  have hYp_gt_a : pos a a < pos a yp := by
    rw [pos_self]
    omega
  have hQ_lt_Yp : pos a q < pos a yp := by omega
  have hqm_lt_Yp : pos a qprev < pos a yp := by omega
  -- A path through `H` between `a` and `l`.
  obtain ⟨W, zW, hzW, hzWa, hzWl, hzWH⟩ :=
    exists_HPath hcyc hconn hdisj hnext.att_a hl (Ne.symm hla)
  -- The successor of `l` is either `a` (when `l` is the last index) or sits
  -- at position one after `l`.
  have hposul_of_ne : ul ≠ a → pos a ul = pos a l + 1 := by
    intro hne
    have h' : cSucc l ≠ a := hne
    have h := pos_cSucc_of_ne (base := a) (a := l) h'
    simpa [ul] using h
  have hul_a_pos : ul = a → pos a l = L - 1 := by
    intro h
    have hcs : cSucc l = a := by simpa [ul] using h
    exact pos_eq_pred_of_cSucc_eq_base hL (base := a) (a := l) hcs
  -- Segments and edge-arcs.
  let seg0 : G.Walk (cyc a) (cyc ul) := (cycSegWalk hc ul a).reverse
  let edge1 : Arc G cyc H (cyc ul) (cyc q) := Arc.of_adj hq_adj.symm
  let segQY : G.Walk (cyc q) (cyc y) := cycSegWalk hc q y
  let segU1QM : G.Walk (cyc (cSucc a)) (cyc qprev) := cycSegWalk hc (cSucc a) qprev
  let edgeP : Arc G cyc H (cyc qprev) (cyc yp) := Arc.of_adj hqm_adj
  let segYPL : G.Walk (cyc yp) (cyc l) := cycSegWalk hc yp l
  have hseg0_path : seg0.IsPath := (cycSegWalk_isPath hc ul a).reverse
  have hsegQY_path : segQY.IsPath := cycSegWalk_isPath hc q y
  have hsegU1QM_path : segU1QM.IsPath := cycSegWalk_isPath hc (cSucc a) qprev
  have hsegYPL_path : segYPL.IsPath := cycSegWalk_isPath hc yp l
  -- Tail-membership descriptions.
  have hmem_P0 : ∀ t : Fin L,
      cyc t ∈ seg0.support.tail ↔ ul ≠ a ∧ pos a ul ≤ pos a t := by
    intro t
    by_cases hul : ul = a
    · constructor
      · intro hz
        have hz' : cyc t ∈ (cycSegWalk hc ul a).reverse.support.tail := by
          simpa [seg0] using hz
        have h := (mem_cycSegWalk_reverse_tail_iff hc (u := ul) (v := a) (t := t)).mp hz'
        rcases h with ⟨hle, hne⟩
        have haa : fdist ul a = 0 := by
          rw [hul]
          exact fdist_eq_zero_iff.mpr rfl
        have hzero : fdist ul t = 0 := by omega
        have hul_eq_t : ul = t := fdist_eq_zero_iff.mp hzero
        exfalso
        exact hne (by rw [← hul_eq_t, hul])
      · intro hcon
        exact absurd hul hcon.1
    · constructor
      · intro hz
        have hz' : cyc t ∈ (cycSegWalk hc ul a).reverse.support.tail := by
          simpa [seg0] using hz
        have hgt : pos a a < pos a ul := by
          rw [pos_self, hposul_of_ne hul]
          omega
        have h := (mem_cycSegWalk_reverse_tail_pos_of_gt hc (base := a) (u := ul)
          (v := a) (t := t) hgt).mp hz'
        refine ⟨hul, ?_⟩
        rcases h with hge | hlt0
        · exact hge
        · rw [pos_self] at hlt0
          omega
      · rintro ⟨_, hge⟩
        have hgt : pos a a < pos a ul := by
          rw [pos_self, hposul_of_ne hul]
          omega
        have h := (mem_cycSegWalk_reverse_tail_pos_of_gt hc (base := a) (u := ul)
          (v := a) (t := t) hgt).mpr (Or.inl hge)
        simpa [seg0] using h
  have mem_QY : ∀ {t : Fin L},
      cyc t ∈ segQY.support.tail ↔ pos a q < pos a t ∧ pos a t ≤ pos a y := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := q) (v := y)
      (t := t) (le_of_lt hQ_lt_Y)
    simpa [segQY] using h
  have hua_le_qm : pos a (cSucc a) ≤ pos a qprev := by omega
  have mem_U1QM : ∀ {t : Fin L},
      cyc t ∈ segU1QM.support.tail ↔ pos a (cSucc a) < pos a t ∧
        pos a t ≤ pos a qprev := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := cSucc a)
      (v := qprev) (t := t) hua_le_qm
    simpa [segU1QM] using h
  have mem_YPL : ∀ {t : Fin L},
      cyc t ∈ segYPL.support.tail ↔ pos a yp < pos a t ∧ pos a t ≤ pos a l := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := yp) (v := l)
      (t := t) (le_of_lt hyp_lt_l)
    simpa [segYPL] using h
  -- Cycle-only tails.
  have hwC_P0 : ∀ z ∈ seg0.support.tail, Cmem cyc z := by
    intro z hz
    have hz' : z ∈ (cycSegWalk hc ul a).reverse.support.tail := by
      simpa [seg0] using hz
    exact cycSegWalk_reverse_tail_mem_Cmem hc ul a hz'
  have hwC_QY : ∀ z ∈ segQY.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc q y (by simpa [segQY] using hz)
  have hwC_U1QM : ∀ z ∈ segU1QM.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc (cSucc a) qprev (by simpa [segU1QM] using hz)
  have hwC_YPL : ∀ z ∈ segYPL.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc yp l (by simpa [segYPL] using hz)
  have hwC_edge1 : ∀ z ∈ edge1.p.support.tail, Cmem cyc z := by
    intro z hz
    have hz' : z ∈ (Arc.of_adj (G := G) (cyc := cyc) (H := H) hq_adj.symm).p.support.tail := by
      simpa [edge1] using hz
    rw [mem_tail_arc_of_adj] at hz'
    subst z
    exact ⟨q, rfl⟩
  have hwC_edgeP : ∀ z ∈ edgeP.p.support.tail, Cmem cyc z := by
    intro z hz
    have hz' : z ∈ (Arc.of_adj (G := G) (cyc := cyc) (H := H) hqm_adj).p.support.tail := by
      simpa [edgeP] using hz
    rw [mem_tail_arc_of_adj] at hz'
    subst z
    exact ⟨yp, rfl⟩
  -- Positional exclusions.
  have hnot_P0_of_pos_le_l : ∀ {t : Fin L}, pos a t ≤ pos a l →
      cyc t ∉ seg0.support.tail := by
    intro t ht hz
    have hm := (hmem_P0 t).mp hz
    have hge := hm.2
    rw [hposul_of_ne hm.1] at hge
    omega
  have hnot_a_P0 : cyc a ∉ seg0.support.tail := by
    apply hnot_P0_of_pos_le_l
    rw [pos_self]
    omega
  have hnot_u1_P0 : cyc (cSucc a) ∉ seg0.support.tail := by
    apply hnot_P0_of_pos_le_l
    rw [hua1]
    have hcpos : 0 < pos a c := by
      have : 0 < fdist a c := fdist_pos_of_ne (Ne.symm hca)
      exact this
    omega
  have hnot_q_P0 : cyc q ∉ seg0.support.tail :=
    hnot_P0_of_pos_le_l hQ_lt_l.le
  have hnot_yp_P0 : cyc yp ∉ seg0.support.tail :=
    hnot_P0_of_pos_le_l hyp_lt_l.le
  have hnot_q_QY : cyc q ∉ segQY.support.tail := by
    intro hz
    have hm := (mem_QY (t := q)).mp hz
    omega
  have hnot_u1_QY : cyc (cSucc a) ∉ segQY.support.tail := by
    intro hz
    have hm := (mem_QY (t := cSucc a)).mp hz
    rw [hua1] at hm
    omega
  have hnot_yp_QY : cyc yp ∉ segQY.support.tail := by
    intro hz
    have hm := (mem_QY (t := yp)).mp hz
    have hp := hyp_a_pos
    omega
  have hnot_u1_U1QM : cyc (cSucc a) ∉ segU1QM.support.tail := by
    intro hz
    have hm := (mem_U1QM (t := cSucc a)).mp hz
    rw [hua1] at hm
    omega
  have hnot_a_U1QM : cyc a ∉ segU1QM.support.tail := by
    intro hz
    have hm := (mem_U1QM (t := a)).mp hz
    have h0 : pos a a = 0 := pos_self a
    omega
  have hnot_yp_U1QM : cyc yp ∉ segU1QM.support.tail := by
    intro hz
    have hm := (mem_U1QM (t := yp)).mp hz
    omega
  have hnot_q_U1QM : cyc q ∉ segU1QM.support.tail := by
    intro hz
    have hm := (mem_U1QM (t := q)).mp hz
    omega
  have hnot_a_QY : cyc a ∉ segQY.support.tail := by
    intro hz
    have hm := (mem_QY (t := a)).mp hz
    have h0 : pos a a = 0 := pos_self a
    omega
  have hnot_yp_YPL : cyc yp ∉ segYPL.support.tail := by
    intro hz
    have hm := (mem_YPL (t := yp)).mp hz
    omega
  have hnot_a_YPL : cyc a ∉ segYPL.support.tail := by
    intro hz
    have hm := (mem_YPL (t := a)).mp hz
    have h0 : pos a a = 0 := pos_self a
    omega
  have hnot_u1_YPL : cyc (cSucc a) ∉ segYPL.support.tail := by
    intro hz
    have hm := (mem_YPL (t := cSucc a)).mp hz
    rw [hua1] at hm
    omega
  have hnot_q_YPL : cyc q ∉ segYPL.support.tail := by
    intro hz
    have hm := (mem_YPL (t := q)).mp hz
    omega
  have hnot_q_edgeP : cyc q ∉ edgeP.p.support.tail := by
    intro hz
    have hz' : cyc q ∈ (Arc.of_adj (G := G) (cyc := cyc) (H := H) hqm_adj).p.support.tail := by
      simpa [edgeP] using hz
    rw [mem_tail_arc_of_adj] at hz'
    have hidx := hcyc hz'
    have hp := congrArg (pos a) hidx
    omega
  have hnot_u1_edgeP : cyc (cSucc a) ∉ edgeP.p.support.tail := by
    intro hz
    have hz' : cyc (cSucc a) ∈ (Arc.of_adj (G := G) (cyc := cyc) (H := H) hqm_adj).p.support.tail := by
      simpa [edgeP] using hz
    rw [mem_tail_arc_of_adj] at hz'
    have hidx := hcyc hz'
    have hp := congrArg (pos a) hidx
    rw [hua1] at hp
    omega
  have hnot_u1_edge1 : cyc (cSucc a) ∉ edge1.p.support.tail := by
    intro hz
    have hz' : cyc (cSucc a) ∈ (Arc.of_adj (G := G) (cyc := cyc) (H := H) hq_adj.symm).p.support.tail := by
      simpa [edge1] using hz
    rw [mem_tail_arc_of_adj] at hz'
    have hidx := hcyc hz'
    have hp := congrArg (pos a) hidx
    rw [hua1] at hp
    omega
  have hnot_a_Bsymm : cyc a ∉ B.symm.p.support.tail := by
    intro hz
    have hz' : cyc a ∈ B.p.reverse.support.tail := by simpa [Arc.symm] using hz
    have hEq := arc_reverse_Cmem_of_mem_tail B ⟨cSucc a, rfl⟩ hz' ⟨a, rfl⟩
    have hidx := hcyc hEq
    have hp := congrArg (pos a) hidx
    rw [hua1, pos_self] at hp
    omega
  have hnot_u1_Wrev : cyc (cSucc a) ∉ W.symm.p.support.tail := by
    intro hz
    have hEq := W.symm.Cmem_of_mem_tail hdisj hz ⟨cSucc a, rfl⟩
    have hidx := hcyc hEq
    have hp := congrArg (pos a) hidx
    rw [hua1, pos_self] at hp
    omega
  -- Internal disjointness of the first chain `P`.
  have hd_P0_edge1 : seg0.support.tail.Disjoint edge1.p.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edge1 ⟨q, rfl⟩ hwC_P0 hnot_q_P0
    exact h.symm
  have hd_P0_QY : seg0.support.tail.Disjoint segQY.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc ul a (by simpa [seg0] using hz1)
    have hm1 := (hmem_P0 t).mp (by simpa [seg0] using hz1)
    have hm2 := (mem_QY (t := t)).mp (by simpa [segQY] using hz2)
    have hge := hm1.2
    rw [hposul_of_ne hm1.1] at hge
    omega
  have hd_P0_Bsymm : seg0.support.tail.Disjoint B.symm.p.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_P0 hnot_u1_P0
    exact h.symm
  have hd_edge1_QY : edge1.p.support.tail.Disjoint segQY.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edge1 ⟨q, rfl⟩ hwC_QY hnot_q_QY
    exact h
  have hd_edge1_Bsymm : edge1.p.support.tail.Disjoint B.symm.p.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_edge1 hnot_u1_edge1
    exact h.symm
  have hd_QY_Bsymm : segQY.support.tail.Disjoint B.symm.p.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_QY hnot_u1_QY
    exact h.symm
  -- Internal disjointness of the second chain `Q`.
  have hd_U1QM_edgeP : segU1QM.support.tail.Disjoint edgeP.p.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edgeP ⟨yp, rfl⟩ hwC_U1QM hnot_yp_U1QM
    exact h.symm
  have hd_U1QM_YPL : segU1QM.support.tail.Disjoint segYPL.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc (cSucc a) qprev (by simpa [segU1QM] using hz1)
    have hm1 := (mem_U1QM (t := t)).mp (by simpa [segU1QM] using hz1)
    have hm2 := (mem_YPL (t := t)).mp (by simpa [segYPL] using hz2)
    omega
  have hd_U1QM_Wrev : segU1QM.support.tail.Disjoint W.symm.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C W.symm hdisj hwC_U1QM hnot_a_U1QM
    exact h.symm
  have hd_edgeP_YPL : edgeP.p.support.tail.Disjoint segYPL.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edgeP ⟨yp, rfl⟩ hwC_YPL hnot_yp_YPL
    exact h
  have hd_edgeP_Wrev : edgeP.p.support.tail.Disjoint W.symm.p.support.tail := by
    have hne : cyc yp ≠ cyc a := by
      intro hEq
      exact hyp_ne_a (hcyc hEq)
    exact arc_tail_disjoint_HPath_tail edgeP W.symm hdisj hne
  have hd_YPL_Wrev : segYPL.support.tail.Disjoint W.symm.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C W.symm hdisj hwC_YPL hnot_a_YPL
    exact h.symm
  -- Cross disjointness between `P` and `Q`.
  have hd_P0_U1QM : seg0.support.tail.Disjoint segU1QM.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc ul a (by simpa [seg0] using hz1)
    have hm1 := (hmem_P0 t).mp (by simpa [seg0] using hz1)
    have hm2 := (mem_U1QM (t := t)).mp (by simpa [segU1QM] using hz2)
    have hge := hm1.2
    rw [hposul_of_ne hm1.1] at hge
    omega
  have hd_P0_edgeP : seg0.support.tail.Disjoint edgeP.p.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edgeP ⟨yp, rfl⟩ hwC_P0 hnot_yp_P0
    exact h.symm
  have hd_P0_YPL : seg0.support.tail.Disjoint segYPL.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc ul a (by simpa [seg0] using hz1)
    have hm1 := (hmem_P0 t).mp (by simpa [seg0] using hz1)
    have hm2 := (mem_YPL (t := t)).mp (by simpa [segYPL] using hz2)
    have hge := hm1.2
    rw [hposul_of_ne hm1.1] at hge
    omega
  have hd_P0_Wrev : seg0.support.tail.Disjoint W.symm.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C W.symm hdisj hwC_P0 hnot_a_P0
    exact h.symm
  have hd_edge1_U1QM : edge1.p.support.tail.Disjoint segU1QM.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edge1 ⟨q, rfl⟩ hwC_U1QM hnot_q_U1QM
    exact h
  have hd_edge1_edgeP : edge1.p.support.tail.Disjoint edgeP.p.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edge1 ⟨q, rfl⟩ hwC_edgeP hnot_q_edgeP
    exact h
  have hd_edge1_YPL : edge1.p.support.tail.Disjoint segYPL.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edge1 ⟨q, rfl⟩ hwC_YPL hnot_q_YPL
    exact h
  have hd_edge1_Wrev : edge1.p.support.tail.Disjoint W.symm.p.support.tail := by
    have hne : cyc q ≠ cyc a := by
      intro hEq
      exact hq_ne_a (hcyc hEq)
    exact arc_tail_disjoint_HPath_tail edge1 W.symm hdisj hne
  have hd_QY_U1QM : segQY.support.tail.Disjoint segU1QM.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc q y (by simpa [segQY] using hz1)
    have hm1 := (mem_QY (t := t)).mp (by simpa [segQY] using hz1)
    have hm2 := (mem_U1QM (t := t)).mp (by simpa [segU1QM] using hz2)
    omega
  have hd_QY_edgeP : segQY.support.tail.Disjoint edgeP.p.support.tail := by
    have h := arc_tail_disjoint_of_tail_C edgeP ⟨yp, rfl⟩ hwC_QY hnot_yp_QY
    exact h.symm
  have hd_QY_YPL : segQY.support.tail.Disjoint segYPL.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc q y (by simpa [segQY] using hz1)
    have hm1 := (mem_QY (t := t)).mp (by simpa [segQY] using hz1)
    have hm2 := (mem_YPL (t := t)).mp (by simpa [segYPL] using hz2)
    omega
  have hd_QY_Wrev : segQY.support.tail.Disjoint W.symm.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C W.symm hdisj hwC_QY hnot_a_QY
    exact h.symm
  have hd_Bsymm_U1QM : B.symm.p.support.tail.Disjoint segU1QM.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_U1QM hnot_u1_U1QM
    exact h
  have hd_Bsymm_edgeP : B.symm.p.support.tail.Disjoint edgeP.p.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_edgeP hnot_u1_edgeP
    exact h
  have hd_Bsymm_YPL : B.symm.p.support.tail.Disjoint segYPL.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨cSucc a, rfl⟩ hwC_YPL hnot_u1_YPL
    exact h
  have hd_Bsymm_Wrev : B.symm.p.support.tail.Disjoint W.symm.p.support.tail := by
    have hne : cyc (cSucc a) ≠ cyc a := by
      intro hEq
      have hidx := hcyc hEq
      have hp := congrArg (pos a) hidx
      rw [hua1, pos_self] at hp
      omega
    exact arc_reverse_tail_disjoint_HPath_tail B W.symm hdisj ⟨cSucc a, rfl⟩ hne
  -- Assemble the two chains.
  let P : Chain V G (cyc a) (cyc (cSucc a)) :=
    Chain.cons seg0 (Chain.cons edge1.p (Chain.cons segQY
      (Chain.cons B.symm.p (Chain.nil (G := G) (cyc (cSucc a))))))
  have hPpath : P.AllPath :=
    ⟨hseg0_path, edge1.isPath, hsegQY_path, B.isPath.reverse, trivial⟩
  have hPpair : P.PairTail :=
    chain4_pairTail seg0 edge1.p segQY B.symm.p
      hd_P0_edge1 hd_P0_QY hd_P0_Bsymm
      hd_edge1_QY hd_edge1_Bsymm hd_QY_Bsymm
  let Q : Chain V G (cyc (cSucc a)) (cyc a) :=
    Chain.cons segU1QM (Chain.cons edgeP.p (Chain.cons segYPL
      (Chain.cons W.symm.p (Chain.nil (G := G) (cyc a)))))
  have hQpath : Q.AllPath :=
    ⟨hsegU1QM_path, edgeP.isPath, hsegYPL_path, W.isPath.reverse, trivial⟩
  have hQpair : Q.PairTail :=
    chain4_pairTail segU1QM edgeP.p segYPL W.symm.p
      hd_U1QM_edgeP hd_U1QM_YPL hd_U1QM_Wrev
      hd_edgeP_YPL hd_edgeP_Wrev hd_YPL_Wrev
  have hcross : ∀ u ∈ P.tails, ∀ v ∈ Q.tails, u.Disjoint v := by
    intro u hu v hv
    simp only [P, Q, Chain.tails, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl
    · exact hd_P0_U1QM
    · exact hd_P0_edgeP
    · exact hd_P0_YPL
    · exact hd_P0_Wrev
    · exact hd_edge1_U1QM
    · exact hd_edge1_edgeP
    · exact hd_edge1_YPL
    · exact hd_edge1_Wrev
    · exact hd_QY_U1QM
    · exact hd_QY_edgeP
    · exact hd_QY_YPL
    · exact hd_QY_Wrev
    · exact hd_Bsymm_U1QM
    · exact hd_Bsymm_edgeP
    · exact hd_Bsymm_YPL
    · exact hd_Bsymm_Wrev
  -- Start vertices are not in their own chains.
  have ha_not_tails : cyc a ∉ P.tails.flatten := by
    intro hm
    simp only [P, Chain.tails, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hm
    rcases hm with h1 | h2 | h3 | h4
    · exact hnot_a_P0 h1
    · have hz' : cyc a ∈ (Arc.of_adj (G := G) (cyc := cyc) (H := H) hq_adj.symm).p.support.tail := by
        simpa [edge1] using h2
      rw [mem_tail_arc_of_adj] at hz'
      have hidx := hcyc hz'
      have hp := congrArg (pos a) hidx
      rw [pos_self] at hp
      omega
    · exact hnot_a_QY h3
    · exact hnot_a_Bsymm h4
  have hu1_not_tails : cyc (cSucc a) ∉ Q.tails.flatten := by
    intro hm
    simp only [Q, Chain.tails, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hm
    rcases hm with h1 | h2 | h3 | h4
    · exact hnot_u1_U1QM h1
    · have hz' : cyc (cSucc a) ∈ (Arc.of_adj (G := G) (cyc := cyc) (H := H) hqm_adj).p.support.tail := by
        simpa [edgeP] using h2
      rw [mem_tail_arc_of_adj] at hz'
      have hidx := hcyc hz'
      have hp := congrArg (pos a) hidx
      rw [hua1, hyp_a_pos] at hp
      omega
    · exact hnot_u1_YPL h3
    · exact hnot_u1_Wrev h4
  -- Length computation.
  have hPtot : P.totalLength = seg0.length + edge1.p.length + segQY.length + B.symm.p.length := by
    simp [P, Chain.totalLength, Nat.add_assoc]
  have hQtot : Q.totalLength = segU1QM.length + edgeP.p.length + segYPL.length + W.symm.p.length := by
    simp [Q, Chain.totalLength, Nat.add_assoc]
  have hQY_len : segQY.length = pos a y - pos a q := by
    dsimp only [segQY]
    exact cycSegWalk_length_eq_pos_sub hc (le_of_lt hQ_lt_Y)
  have hU1QM_len : segU1QM.length = pos a qprev - 1 := by
    dsimp only [segU1QM]
    rw [cycSegWalk_length_eq_pos_sub hc hua_le_qm, hua1]
  have hYPL_len : segYPL.length = pos a l - pos a yp := by
    dsimp only [segYPL]
    exact cycSegWalk_length_eq_pos_sub hc (le_of_lt hyp_lt_l)
  have hEdge1_len : edge1.p.length = 1 := rfl
  have hEdgeP_len : edgeP.p.length = 1 := rfl
  have hBsym_len : B.symm.p.length = B.p.length := by
    change B.p.reverse.length = B.p.length
    exact Walk.length_reverse B.p
  have hWrev_len : W.symm.p.length = W.p.length := by
    change W.p.reverse.length = W.p.length
    exact Walk.length_reverse W.p
  have hWlen : 2 ≤ W.p.length := W.length_ge_two hzW hzWa hzWl
  have hBlen : 1 ≤ B.p.length := by
    apply isPath_one_le_length_of_ne B.isPath
    intro hEq
    have hidx := hcyc hEq
    have hp := congrArg (pos a) hidx
    rw [hua1] at hp
    omega
  have hseg0_len_a : ul = a → seg0.length = 0 := by
    intro h
    dsimp only [seg0]
    rw [Walk.length_reverse, h]
    rw [cycSegWalk_length]
    exact fdist_eq_zero_iff.mpr rfl
  have hseg0_len_ne : ul ≠ a → seg0.length = L - pos a l - 1 := by
    intro hne
    dsimp only [seg0]
    rw [Walk.length_reverse, cycSegWalk_length]
    have hgt : pos a a < pos a ul := by
      rw [pos_self, hposul_of_ne hne]
      omega
    have hfd : fdist ul a = L - pos a ul + pos a a :=
      fdist_eq_wrap_of_pos_gt a ul a hgt
    rw [hfd, pos_self, hposul_of_ne hne]
    omega
  have hlen : L < P.totalLength + Q.totalLength := by
    by_cases hul : ul = a
    · have hlpred : pos a l = L - 1 := hul_a_pos hul
      rw [hPtot, hQtot, hseg0_len_a hul, hQY_len, hU1QM_len, hYPL_len,
        hEdge1_len, hEdgeP_len, hBsym_len, hWrev_len, hqm_pos, hyp_a_pos]
      omega
    · have hlen0 : seg0.length = L - pos a l - 1 := hseg0_len_ne hul
      rw [hPtot, hQtot, hlen0, hQY_len, hU1QM_len, hYPL_len,
        hEdge1_len, hEdgeP_len, hBsym_len, hWrev_len, hqm_pos, hyp_a_pos]
      omega
  have hlP : 1 < P.totalLength := by
    rw [hPtot, hEdge1_len]
    have hB1 := hBlen
    omega
  have hlQ : 1 < Q.totalLength := by
    rw [hQtot, hEdgeP_len]
    have hW2 := hWlen
    omega
  exact Chain.false_of_two_chains hmax P Q hPpath hQpath hPpair hQpair
    ha_not_tails hu1_not_tails hcross hlP hlQ hlen

/-- Ordered component of (11): in the ordered configuration, if two arcs from
`u_a` end at `y` and a strictly later `y'` in the `(c,c')`-segment, then `y'`
is the successor of `y` on `C`. -/
lemma ordered_pos_eq_succ_of_lemma10_11 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy2 : 2 ≤ pos c y) (hlt : pos c y < pos c y')
    (hy'_le : pos c y' ≤ fdist c c')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y')) :
    pos c y' = pos c y + 1 := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  by_contra hpos_ne
  have hyplus_pos_c : pos c (cSucc y) = pos c y + 1 := by
    apply pos_cSucc_of_lt hL (base := c) (t := y)
    have hdlt : fdist c c' < L := fdist_lt c c'
    omega
  have hne_succ : y' ≠ cSucc y := by
    intro hEq
    apply hpos_ne
    rw [hEq, hyplus_pos_c]
  have hy_lt_yplus_c : pos c y < pos c (cSucc y) := by
    rw [hyplus_pos_c]
    omega
  have hyplus_lt_y'_c : pos c (cSucc y) < pos c y' := by
    rcases lt_or_eq_of_le (show pos c y + 1 ≤ pos c y' by omega) with hlt' | heq
    · rwa [hyplus_pos_c]
    · exfalso
      apply hne_succ
      apply pos_injective c
      rw [hyplus_pos_c, heq]
  have hy_lt_d : pos c y < fdist c c' := by omega
  have hmin_c : fdist c c' ≤ fdist c a := hcnext.min hnext.att_a (Ne.symm hca)
  have hy'_fd_le : pos c y' ≤ fdist c c' := by simpa [pos] using hy'_le
  have hcyp_lt_y' : pos c (cSucc y) < pos c y' := hyplus_lt_y'_c
  have hy_not_att : ¬ AttIdx G cyc H y := by
    apply hcnext.not_att_of_inner
    · have hfy : fdist c y = pos c y := rfl
      omega
    · exact hy_lt_d
  have hyp_ne_a : cSucc y ≠ a := by
    intro hEq
    have hpa : pos c (cSucc y) = fdist c a := by
      have := congrArg (pos c) hEq
      simpa [pos] using this
    have h2 : pos c y' < fdist c a := by
      have h3 : fdist c c' ≤ fdist c a := hmin_c
      omega
    omega
  have hyp_a_pos : pos a (cSucc y) = pos a y + 1 := by
    have h := pos_cSucc_of_ne (base := a) (a := y) hyp_ne_a
    exact h
  have hy_pos_add : pos a y = pos a c + pos c y := by
    apply pos_add_of_sum_lt
    have hfa : fdist c a = L - pos a c := by
      have hsum := fdist_add_fdist_eq (i := c) (j := a) hca
      have : fdist a c = pos a c := rfl
      omega
    omega
  have hD2 : 2 ≤ fdist a b := hnext.fdist_ge_two hmax hconn hdisj
  have hDlt : fdist a b < L := fdist_lt a b
  have hDle_c : fdist a b ≤ pos a c := by
    simpa [pos] using hnext.min hcnext.att_a hca
  have hua1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hp1_pos : pos a (cSucc (cSucc a)) = 2 := by
    have hltL : pos a (cSucc a) + 1 < L := by omega
    have h := pos_cSucc_of_lt hL (base := a) (t := cSucc a) hltL
    omega
  have hp_w1 : pos a (cPred b) = fdist a b - 1 := by
    have h := pos_cPred_of_ne (base := a) (a := b) hnext.ne
    simpa [pos] using h
  have hua_ne_wb : cSucc a ≠ cPred b := by
    have hy_open : OnOpen c c' y := by
      unfold OnOpen
      exact ⟨by change 0 < pos c y; omega, hy_lt_d⟩
    have hne := (lemma6 hmax hconn hdisj hnext hcnext hca hy_open B halpha).1
    intro h
    exact hne (congrArg cyc h)
  have hD3 : 3 ≤ fdist a b := by
    by_contra hlt3
    have hD : fdist a b = 2 := by omega
    have hw_eq : cPred b = cSucc a := by
      apply pos_injective a
      rw [hp_w1, hua1]
      omega
    exact hua_ne_wb hw_eq.symm
  have h_pw : pos a (cSucc (cSucc a)) ≤ pos a (cPred b) := by
    rw [hp1_pos, hp_w1]
    omega
  have hnotw : ¬ G.Adj (cyc (cPred b)) (cyc (cSucc y)) :=
    not_adj_wPred_succ hmax hconn hdisj hnext hcnext hca halpha hy2 hlt hy'_le
      hne_succ B B'
  obtain ⟨q, hq_p, hq_w, hq_notadj, hq_min⟩ :=
    exists_first_not_adj (G := G) (cyc := cyc) (base := a)
      (p := cSucc (cSucc a)) (w := cPred b) (t := cSucc y) h_pw hnotw
  have hq_ge2 : 2 ≤ pos a q := by
    have := hq_p
    rw [hp1_pos] at this
    exact this
  have hq_lt_D : pos a q < fdist a b := by
    have h := hq_w
    rw [hp_w1] at h
    omega
  have hq_ne_a : q ≠ a := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [pos_self] at hp
    omega
  have hq_not_att : ¬ AttIdx G cyc H q := by
    apply hnext.not_att_of_inner
    · have hfq : fdist a q = pos a q := rfl
      omega
    · exact hq_lt_D
  have hq_not_H : cyc q ∉ H := by
    intro hm
    exact hdisj (cyc q) hm q rfl
  let qprev : Fin L := cPred q
  have hqm_pos : pos a qprev = pos a q - 1 := by
    have h := pos_cPred_of_ne (base := a) (a := q) (Ne.symm hq_ne_a)
    simpa [pos, qprev] using h
  have hqm_ne_a : qprev ≠ a := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hqm_pos, pos_self] at hp
    omega
  have hqm_not_att : ¬ AttIdx G cyc H qprev := by
    by_cases hqm1 : pos a qprev = 1
    · have hqprev_eq : qprev = cSucc a := by
        apply pos_injective a
        rw [hqm1, hua1]
      intro hatt
      exact false_of_att_consec hmax hconn hdisj hnext.att_a (by rwa [hqprev_eq] at hatt)
    · apply hnext.not_att_of_inner
      · have hfqm : fdist a qprev = pos a qprev := rfl
        omega
      · have hqm_lt_q : pos a qprev < pos a q := by omega
        change fdist a qprev < fdist a b
        have hfqm : fdist a qprev = pos a qprev := rfl
        have hfq : fdist a q = pos a q := rfl
        omega
  have hqU_not : cyc q ∉ USucc G cyc H := by
    intro hmem
    rw [mem_USucc] at hmem
    obtain ⟨i, hi, heq⟩ := hmem
    have hidx : cSucc i = q := hcyc heq
    have hsuccprev : cSucc qprev = q := by
      simpa [qprev] using cSucc_cPred q
    have hi_eq : i = qprev := cSucc_injective (by rw [hidx, hsuccprev])
    exact hqm_not_att (hi_eq ▸ hi)
  have hyp_U_not : cyc (cSucc y) ∉ USucc G cyc H := by
    intro hmem
    rw [mem_USucc] at hmem
    obtain ⟨i, hi, heq⟩ := hmem
    have hidx : cSucc i = cSucc y := hcyc heq
    have hi_eq : i = y := cSucc_injective hidx
    exact hy_not_att (hi_eq ▸ hi)
  have hyp_att_not : ¬ AttIdx G cyc H (cSucc y) := by
    apply hcnext.not_att_of_inner
    · have hfc : fdist c (cSucc y) = pos c (cSucc y) := rfl
      have h := hy_lt_yplus_c
      omega
    · exact lt_of_lt_of_le hyplus_lt_y'_c hy'_fd_le
  have hyp_not_H : cyc (cSucc y) ∉ H := by
    intro hm
    exact hdisj (cyc (cSucc y)) hm (cSucc y) rfl
  obtain ⟨h, hhH, hh_adj_a⟩ := hnext.att_a
  have hh_U_not : h ∉ USucc G cyc H := by
    intro hmem
    rw [mem_USucc] at hmem
    obtain ⟨i, _, heq⟩ := hmem
    exact hdisj h hhH (cSucc i) heq.symm
  have hq_lt_yp_a : pos a q < pos a (cSucc y) := by
    have hq_lt_c : pos a q < pos a c := by omega
    have hc_lt_y : pos a c < pos a y := by
      rw [hy_pos_add]
      omega
    have hY_lt_Yp : pos a y < pos a (cSucc y) := by
      rw [hyp_a_pos]
      omega
    omega
  have hq_ne_yp : cyc q ≠ cyc (cSucc y) := by
    intro heq
    have hidx := hcyc heq
    have hp := congrArg (pos a) hidx
    omega
  have hu1_mem_U : cyc (cSucc a) ∈ USucc G cyc H := by
    rw [mem_USucc]
    exact ⟨a, hnext.att_a, rfl⟩
  let U : Finset V := USucc G cyc H
  let u1 : V := cyc (cSucc a)
  have hu1_mem_U' : u1 ∈ U := by simpa [U, u1] using hu1_mem_U
  -- Assume there is no attachment successor other than `u_a` adjacent to `q`.
  have hex_l : ∃ l : Fin L, AttIdx G cyc H l ∧ l ≠ a ∧
      G.Adj (cyc q) (cyc (cSucc l)) := by
    by_contra hnone
    have hq_no_U : ∀ l : Fin L, AttIdx G cyc H l → l ≠ a →
        ¬ G.Adj (cyc q) (cyc (cSucc l)) := by
      intro l hl hla hadj
      exact hnone ⟨l, hl, hla, hadj⟩
    have hhyp_no_U : ∀ l : Fin L, AttIdx G cyc H l → l ≠ a →
        ¬ G.Adj (cyc (cSucc y)) (cyc (cSucc l)) := by
      intro l hl hla hadj
      have hla_eq : l = a :=
        inner_adj_uSucc_eq_a hmax hconn hdisj hnext hcnext hca halpha
          hy2 hy'_le B B' hy_lt_yplus_c hyplus_lt_y'_c hl hadj
      exact hla hla_eq
    have hI0 : G.IsIndepSet (((U.erase u1 : Finset V) : Set V)) := by
      intro x hx yv hyv hne hadj
      have hx' : x ∈ U.erase u1 := by simpa only [Finset.mem_coe] using hx
      have hy' : yv ∈ U.erase u1 := by simpa only [Finset.mem_coe] using hyv
      have hxU : x ∈ USucc G cyc H := by
        have := (Finset.mem_erase.mp hx').2
        simpa [U] using this
      have hyU : yv ∈ USucc G cyc H := by
        have := (Finset.mem_erase.mp hy').2
        simpa [U] using this
      exact comp_U_indep hmax hconn hdisj hxU hyU hne hadj
    have hq_no_erase : ∀ u ∈ U.erase u1, ¬ G.Adj (cyc q) u := by
      intro u hu hadj
      have hune : u ≠ u1 := (Finset.mem_erase.mp hu).1
      have huU : u ∈ U := (Finset.mem_erase.mp hu).2
      rw [show U = USucc G cyc H from rfl] at huU
      rw [mem_USucc] at huU
      obtain ⟨i, hi, rfl⟩ := huU
      have hia : i ≠ a := by
        intro hia
        apply hune
        subst i
        rfl
      exact hq_no_U i hi hia hadj
    have hI1 : G.IsIndepSet
        (((insert (cyc q) (U.erase u1) : Finset V) : Set V)) :=
      isIndepSet_insert_of_no_adj hI0 hq_no_erase
    have hhyp_no_insert : ∀ u ∈ insert (cyc q) (U.erase u1),
        ¬ G.Adj (cyc (cSucc y)) u := by
      intro u hu hadj
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | huE
      · exact hq_notadj hadj.symm
      · have hune : u ≠ u1 := (Finset.mem_erase.mp huE).1
        have huU : u ∈ U := (Finset.mem_erase.mp huE).2
        rw [show U = USucc G cyc H from rfl] at huU
        rw [mem_USucc] at huU
        obtain ⟨i, hi, rfl⟩ := huU
        have hia := inner_adj_uSucc_eq_a hmax hconn hdisj hnext hcnext hca halpha
          hy2 hy'_le B B' hy_lt_yplus_c hyplus_lt_y'_c hi hadj
        apply hune
        rw [hia]
    have hI2 : G.IsIndepSet
        (((insert (cyc (cSucc y)) (insert (cyc q) (U.erase u1)) : Finset V) : Set V)) :=
      isIndepSet_insert_of_no_adj hI1 hhyp_no_insert
    have hh_no_insert :
        ∀ u ∈ insert (cyc (cSucc y)) (insert (cyc q) (U.erase u1)),
          ¬ G.Adj h u := by
      intro u hu hadj
      simp only [Finset.mem_insert] at hu
      rcases hu with rfl | rfl | huE
      · exact hyp_att_not ⟨h, hhH, hadj.symm⟩
      · exact hq_not_att ⟨h, hhH, hadj.symm⟩
      · have huU : u ∈ U := (Finset.mem_erase.mp huE).2
        rw [show U = USucc G cyc H from rfl] at huU
        rw [mem_USucc] at huU
        obtain ⟨i, hi, rfl⟩ := huU
        have hattSucc : AttIdx G cyc H (cSucc i) := ⟨h, hhH, hadj.symm⟩
        exact false_of_att_consec hmax hconn hdisj hi hattSucc
    have hI3 : G.IsIndepSet
        (((insert h (insert (cyc (cSucc y)) (insert (cyc q) (U.erase u1)))) : Finset V) : Set V) := by
      simpa using isIndepSet_insert_of_no_adj hI2 hh_no_insert
    let S : Finset V := insert h (insert (cyc (cSucc y)) (insert (cyc q) (U.erase u1)))
    have hq_not_erase : cyc q ∉ U.erase u1 := by
      intro hm
      exact hqU_not (by simpa [U] using (Finset.mem_erase.mp hm).2)
    have hq_not_erase' : cyc q ∉ USucc G cyc H := hqU_not
    have hhyp_not_mem : cyc (cSucc y) ∉ insert (cyc q) (U.erase u1) := by
      intro hm
      rw [Finset.mem_insert] at hm
      rcases hm with heq | hmE
      · exact hq_ne_yp heq.symm
      · exact hyp_U_not (by simpa [U] using (Finset.mem_erase.mp hmE).2)
    have hh_not_mem : h ∉ insert (cyc (cSucc y)) (insert (cyc q) (U.erase u1)) := by
      intro hm
      simp only [Finset.mem_insert] at hm
      rcases hm with heq | heq | hmE
      · exact hdisj h hhH (cSucc y) heq
      · exact hdisj h hhH q heq
      · exact hh_U_not (by simpa [U] using (Finset.mem_erase.mp hmE).2)
    have hS_card : S.card = (AttSet G cyc H).card + 2 := by
      have hcard1 : (insert h (insert (cyc (cSucc y)) (insert (cyc q) (U.erase u1)))).card =
          (insert (cyc (cSucc y)) (insert (cyc q) (U.erase u1))).card + 1 :=
        Finset.card_insert_of_notMem hh_not_mem
      have hcard2 : (insert (cyc (cSucc y)) (insert (cyc q) (U.erase u1))).card =
          (insert (cyc q) (U.erase u1)).card + 1 :=
        Finset.card_insert_of_notMem hhyp_not_mem
      have hcard3 : (insert (cyc q) (U.erase u1)).card =
          (U.erase u1).card + 1 :=
        Finset.card_insert_of_notMem hq_not_erase
      have herase : (U.erase u1).card = U.card - 1 :=
        Finset.card_erase_of_mem hu1_mem_U'
      have hUcard : U.card = (AttSet G cyc H).card := by
        simpa [U] using card_USucc_eq_AttSet (G := G) (cyc := cyc) (H := H) hcyc
      have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u1, hu1_mem_U'⟩
      dsimp only [S]
      rw [hcard1, hcard2, hcard3, herase, hUcard]
      omega
    have hle := halpha S (by simpa [S] using hI3)
    rw [hS_card] at hle
    omega
  obtain ⟨l, hl, hla, hq_adj⟩ := hex_l
  have hq_ne_p1 : q ≠ cSucc (cSucc a) := by
    intro hEq
    have hadjP : G.Adj (cyc (cSucc (cSucc a))) (cyc (cSucc l)) := by
      rw [← hEq]
      exact hq_adj
    have hno := not_nonempty_arc_p1_to_u_l hmax hconn hdisj hnext hcnext hca
      halpha hy2 hlt hy'_le B B' hl hla
    exact hno ⟨Arc.of_adj hadjP⟩
  have hq_gt_p : pos a (cSucc (cSucc a)) < pos a q := by
    rcases lt_or_eq_of_le hq_p with hlt' | heq
    · exact hlt'
    · exfalso
      apply hq_ne_p1
      exact pos_injective a heq.symm
  rcases le_or_gt (pos a l) (pos a c) with hle | hgt
  · exact false_adj_q_to_u_l_class1 hmax hconn hdisj hnext hcnext hca halpha
      hy2 hlt hy'_le hne_succ B hl hla hq_p hq_w hq_gt_p hq_min hq_adj hle
  · exact false_adj_q_to_u_l_class2 hmax hconn hdisj hnext hcnext hca halpha
      hy2 hlt hy'_le hne_succ B hl hla hq_p hq_w hq_gt_p hq_min hq_adj hgt

/-- If a cycle vertex `t` at forward distance at least one from `c` receives an
arc from `u_a`, then its distance from `c` is at least two. -/
lemma two_le_pos_c_of_u_a_arc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' t : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (ht1 : 1 ≤ pos c t)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc t)) :
    2 ≤ pos c t := by
  by_contra hnot
  have hpos1 : pos c t = 1 := by omega
  have ht_eq : t = cSucc c := by
    apply pos_injective c
    rw [hpos1, pos_cSucc_self hmax.1.1 c]
  have Bc : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc c)) := by
    simpa [ht_eq] using B
  exact no_arc_USucc_distinct hmax hconn hdisj (Ne.symm hca)
    hnext.att_a hcnext.att_a Bc

/-- Component of (11) of Bigalke–Jung Lemma 10, in unordered form. -/
theorem lemma10_11 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy1 : 1 ≤ fdist c y) (hy_le : fdist c y ≤ fdist c c')
    (hy1' : 1 ≤ fdist c y') (hy'_le : fdist c y' ≤ fdist c c')
    (hyne : y ≠ y')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y')) :
    fdist c y' = fdist c y + 1 ∨ fdist c y = fdist c y' + 1 := by
  have hpos_ne : pos c y ≠ pos c y' := by
    intro hEq
    exact hyne (pos_injective c hEq)
  rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
  · have hy2 : 2 ≤ pos c y :=
      two_le_pos_c_of_u_a_arc hmax hconn hdisj hnext hcnext hca hy1 B
    have h := ordered_pos_eq_succ_of_lemma10_11 hmax hconn hdisj hnext hcnext hca
      halpha hy2 hlt hy'_le B B'
    exact Or.inl h
  · have hy'2 : 2 ≤ pos c y' :=
      two_le_pos_c_of_u_a_arc hmax hconn hdisj hnext hcnext hca hy1' B'
    have h := ordered_pos_eq_succ_of_lemma10_11 (y := y') (y' := y)
      hmax hconn hdisj hnext hcnext hca halpha hy'2 hgt hy_le B' B
    exact Or.inr h

/-- Component of (12) of Bigalke–Jung Lemma 10, in unordered form. -/
theorem lemma10_12 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy1 : 1 ≤ fdist c y) (hy_le : fdist c y ≤ fdist c c')
    (hy1' : 1 ≤ fdist c y') (hy'_le : fdist c y' ≤ fdist c c')
    (hyne : y ≠ y')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y')) :
    ∀ l : Fin L, AttIdx G cyc H l → l ≠ a →
      ¬ Nonempty (Arc G cyc H (cyc (cSucc (cSucc a))) (cyc (cSucc l))) := by
  have hpos_ne : pos c y ≠ pos c y' := by
    intro hEq
    exact hyne (pos_injective c hEq)
  intro l hl hla
  rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
  · have hy2 : 2 ≤ pos c y :=
      two_le_pos_c_of_u_a_arc hmax hconn hdisj hnext hcnext hca hy1 B
    exact not_nonempty_arc_p1_to_u_l hmax hconn hdisj hnext hcnext hca
      halpha hy2 hlt hy'_le B B' hl hla
  · have hy'2 : 2 ≤ pos c y' :=
      two_le_pos_c_of_u_a_arc hmax hconn hdisj hnext hcnext hca hy1' B'
    exact not_nonempty_arc_p1_to_u_l (y := y') (y' := y)
      hmax hconn hdisj hnext hcnext hca halpha hy'2 hgt hy_le B' B hl hla

/-- **Bigalke–Jung (1979), Lemma 10** (component/arc-faithful form):
for a connected off-cycle component `H` of a longest cycle, two distinct endpoints
`y,y'` in the `(c,c')`-segment joined to `u_a` by arcs must be consecutive on the
cycle, and no attachment successor other than `u_a` receives an arc from
`p_a = cyc (cSucc (cSucc a))`. -/
theorem lemma10 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' y y' : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy1 : 1 ≤ fdist c y) (hy_le : fdist c y ≤ fdist c c')
    (hy1' : 1 ≤ fdist c y') (hy'_le : fdist c y' ≤ fdist c c')
    (hyne : y ≠ y')
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (B' : Arc G cyc H (cyc (cSucc a)) (cyc y')) :
    (fdist c y' = fdist c y + 1 ∨ fdist c y = fdist c y' + 1) ∧
    (∀ l : Fin L, AttIdx G cyc H l → l ≠ a →
      ¬ Nonempty (Arc G cyc H (cyc (cSucc (cSucc a))) (cyc (cSucc l)))) :=
  ⟨lemma10_11 hmax hconn hdisj hnext hcnext hca halpha
      hy1 hy_le hy1' hy'_le hyne B B',
    lemma10_12 hmax hconn hdisj hnext hcnext hca halpha
      hy1 hy_le hy1' hy'_le hyne B B'⟩

end ProofGen.Conjecture199.BJCompLemma10
