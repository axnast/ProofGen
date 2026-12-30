import ProofGen.Conjecture199.Conjecture199BJCompSegments
import ProofGen.Conjecture199.Conjecture199BJCompLemma4
import ProofGen.Conjecture199.Conjecture199BJCompLemma5
import ProofGen.Conjecture199.Conjecture199BJCompLemma6
import ProofGen.Conjecture199.Conjecture199BJCompLemma10
import ProofGen.Conjecture199.Conjecture199BJCompLemma14
import ProofGen.Conjecture199.Conjecture199BJCompIndep
import ProofGen.Conjecture199.Conjecture199BJCompAlphaKit
import ProofGen.Conjecture199.Conjecture199BJArcLemma2
import ProofGen.Conjecture199.Conjecture199BJCompCycleKit

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Lemma 11

Position helpers toward a component-level formalization of Bigalke–Jung (1979)
Lemma 11 (the main Lemma 11 theorem is not yet in this module).

Let `c, d, a` be three consecutive attachment vertices of a connected off-cycle
component `H` (with `a` the successor attachment of `d`, and `c` the predecessor
of `d`).  This module proves the attachment-order facts needed for the paper's
Case I analysis: uniqueness of the left neighbour attachment
(`nextAtt_left_unique`), distinctness of three consecutive attachments
(`three_attachments_distinct`), that no attachment lies strictly inside
`C(u_d, a]` other than expected endpoints (`not_onOpen_inside_to_u_d`,
`att_eq_d_of_onOpen_u_a`, `not_onOpen_u_d_to_u_a_cPred_f`), and that in Case I
the endpoint `y` of the arc from `u_d` cannot be `w_f = cyc (cPred f)`
(`caseI_ne_cPred_f`).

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

namespace ProofGen.Conjecture199.BJCompLemma11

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
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma10
open ProofGen.Conjecture199.BJCompLemma14
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompAlphaKit
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Small elementary helpers -/

/-- The predecessor attachment of a given attachment is unique. -/
lemma nextAtt_left_unique {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a a' b : Fin L} (h : IsNextAtt G cyc H a b) (h' : IsNextAtt G cyc H a' b) :
    a = a' := by
  by_contra hne
  have hle : fdist a b ≤ fdist a a' := h.min h'.att_a (Ne.symm hne)
  have hlt : fdist a b < fdist a a' := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    have ha' : a' = (next^[fdist a b]) a := by
      calc a' = (next^[fdist a a']) a := (next_iter_fdist a a').symm
        _ = (next^[fdist a b]) a := by rw [heq]
    have hb : b = (next^[fdist a b]) a := (next_iter_fdist a b).symm
    exact h'.ne (ha'.trans hb.symm)
  have hpos_gt : pos a a' > pos a b := by simpa [pos] using hlt
  have hpos_a'_a : pos a a < pos a a' := by
    rw [pos_self]
    exact pos_lt_pos_of_ne hne
  have hfd1 : fdist a' b = L - pos a a' + pos a b :=
    fdist_eq_wrap_of_pos_gt a a' b hpos_gt
  have hfd2 : fdist a' a = L - pos a a' := by
    have h' := fdist_eq_wrap_of_pos_gt a a' a hpos_a'_a
    rw [pos_self, Nat.add_zero] at h'
    exact h'
  have hle' : fdist a' b ≤ fdist a' a := h'.min h.att_a hne
  have hposb : 0 < pos a b := h.fdist_pos
  rw [hfd1, hfd2] at hle'
  omega

/-- Three consecutive attachments are pairwise distinct when there are at least
three attachments. -/
lemma three_attachments_distinct {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcard : 3 ≤ (AttSet G cyc H).card)
    {c d a : Fin L} (hcd : IsNextAtt G cyc H c d) (hda : IsNextAtt G cyc H d a) :
    c ≠ d ∧ d ≠ a ∧ c ≠ a := by
  refine ⟨hcd.ne, hda.ne, ?_⟩
  intro hca
  subst a
  have hsub : AttSet G cyc H ⊆ {c, d} := by
    intro x hx
    by_cases hxc : x = c
    · simp [hxc]
    · by_cases hxd : x = d
      · simp [hxd]
      · exfalso
        have hxatt : AttIdx G cyc H x := mem_AttSet.mp hx
        have hdc_pos : pos c d = fdist c d := rfl
        have hdpos : 0 < pos c d := by
          simpa [pos] using fdist_pos_of_ne hcd.ne
        have hfd_dx : fdist d x = pos c x - pos c d := by
          have hle : pos c d ≤ pos c x := by
            simpa [pos] using hcd.min hxatt hxc
          exact fdist_eq_sub_of_pos_le c d x hle
        have hfd_dc : fdist d c = L - pos c d := by
          have h := fdist_eq_wrap_of_pos_gt c d c (by rw [pos_self]; exact hdpos)
          rw [pos_self, Nat.add_zero] at h
          exact h
        have hle := hda.min hxatt hxd
        have hle' : L - pos c d ≤ pos c x - pos c d := by
          simpa [hfd_dc, hfd_dx] using hle
        have hxL : pos c x < L := pos_lt c x
        have hmin_x : pos c d ≤ pos c x := by
          simpa [pos] using hcd.min hxatt hxc
        have hpdL : pos c d ≤ L := le_of_lt (pos_lt c d)
        have hadd := Nat.add_le_add_right hle' (pos c d)
        rw [Nat.sub_add_cancel hpdL, Nat.sub_add_cancel hmin_x] at hadd
        omega
  have hcard_le := Finset.card_le_card hsub
  have hcard2 : ({c, d} : Finset (Fin L)).card ≤ 2 := by
    have := Finset.card_insert_le c {d}
    have hsing : ({d} : Finset (Fin L)).card = 1 := by simp
    omega
  omega

/-- Inside the segment `(c,d)`, no successor of an attachment lies on the open
cycle arc from a point of the segment to `u_d = cSucc d`. -/
lemma not_onOpen_inside_to_u_d {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {c d t l : Fin L} (hcd : IsNextAtt G cyc H c d)
    (ht0 : 0 < pos c t) (htd : pos c t < fdist c d)
    (hl : AttIdx G cyc H l) :
    ¬ OnOpen t (cSucc d) (cSucc l) := by
  intro hOn
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hcd_att : AttIdx G cyc H c := hcd.att_a
  have hd_att : AttIdx G cyc H d := hcd.att_b
  have hpos_ud : pos c (cSucc d) = pos c d + 1 :=
    (pos_cSucc_att hmax hconn hdisj hcd_att hd_att).1
  have hpos_ul : pos c (cSucc l) = pos c l + 1 :=
    (pos_cSucc_att hmax hconn hdisj hcd_att hl).1
  have hud_L : pos c (cSucc d) ≤ L - 1 :=
    (pos_cSucc_att hmax hconn hdisj hcd_att hd_att).2
  have hpd : pos c d = fdist c d := rfl
  have hpt_lt_ud : pos c t < pos c (cSucc d) := by
    rw [hpos_ud]
    omega
  have hfd_tud : fdist t (cSucc d) = pos c (cSucc d) - pos c t :=
    fdist_eq_sub_of_pos_le c t (cSucc d) (le_of_lt hpt_lt_ud)
  have hfd_tul_lt : fdist t (cSucc l) < pos c (cSucc d) - pos c t := by
    rw [← hfd_tud]
    exact hOn.2
  by_cases hlc : l = c
  · subst l
    have hul1 : pos c (cSucc c) = 1 := pos_cSucc_self hL c
    by_cases hpt1 : pos c t = 1
    · have ht_eq : t = cSucc c := by
        apply pos_injective c
        rw [hpt1, hul1]
      rw [ht_eq] at hOn
      have h0 : fdist (cSucc c) (cSucc c) = 0 := fdist_eq_zero_iff.mpr rfl
      have hpos0 := hOn.1
      rw [h0] at hpos0
      exact Nat.lt_irrefl 0 hpos0
    · have hgt : 1 < pos c t := by omega
      have hul_lt_t : pos c (cSucc c) < pos c t := by omega
      have hwrap : fdist t (cSucc c) = L - pos c t + 1 := by
        have h := fdist_eq_wrap_of_pos_gt c t (cSucc c) (by simpa [pos] using hul_lt_t)
        rw [hul1] at h
        omega
      rw [hwrap] at hfd_tul_lt
      omega
  · have hmin : fdist c d ≤ pos c l := by
      simpa [pos] using hcd.min hl hlc
    have hpd : pos c d = fdist c d := rfl
    have hul_ge : pos c (cSucc l) ≥ pos c (cSucc d) := by
      rw [hpos_ul, hpos_ud]
      omega
    have hle : pos c t ≤ pos c (cSucc l) := by
      have hpt_le_ud := le_of_lt hpt_lt_ud
      omega
    have hfd_tul : fdist t (cSucc l) = pos c (cSucc l) - pos c t :=
      fdist_eq_sub_of_pos_le c t (cSucc l) hle
    rw [hfd_tul] at hfd_tul_lt
    omega

/-- If `t` lies strictly inside the segment `(c,d)` and `l` is an attachment,
then `u_l = cSucc l` can lie on the open arc from `t` to `u_a = cSucc a`
only when `l = d`. -/
lemma att_eq_d_of_onOpen_u_a {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {c d a t l : Fin L}
    (hcd : IsNextAtt G cyc H c d) (hda : IsNextAtt G cyc H d a)
    (hca : c ≠ a)
    (ht0 : 0 < pos c t) (htd : pos c t < fdist c d)
    (hl : AttIdx G cyc H l)
    (hOn : OnOpen t (cSucc a) (cSucc l)) : l = d := by
  by_contra hld
  have hL : 3 ≤ L := hmax.1.1
  have hc_att : AttIdx G cyc H c := hcd.att_a
  have hpos_ul : pos c (cSucc l) = pos c l + 1 :=
    (pos_cSucc_att hmax hconn hdisj hc_att hl).1
  have hpos_ua : pos c (cSucc a) = pos c a + 1 :=
    (pos_cSucc_att hmax hconn hdisj hc_att hda.att_b).1
  have hua_le : pos c (cSucc a) ≤ L - 1 :=
    (pos_cSucc_att hmax hconn hdisj hc_att hda.att_b).2
  have hpt_lt_ua : pos c t < pos c (cSucc a) := by
    have hmin : fdist c d ≤ pos c a := by
      simpa [pos] using hcd.min hda.att_b (Ne.symm hca)
    have hd_lt_a : fdist c d < pos c a := by
      refine lt_of_le_of_ne hmin ?_
      intro heq
      have had : a = d := by
        calc a = (next^[fdist c a]) c := (next_iter_fdist c a).symm
          _ = (next^[fdist c d]) c := by rw [show fdist c a = fdist c d from heq.symm]
          _ = d := next_iter_fdist c d
      exact hda.ne had.symm
    rw [hpos_ua]
    omega
  have hfd_tua : fdist t (cSucc a) = pos c (cSucc a) - pos c t :=
    fdist_eq_sub_of_pos_le c t (cSucc a) (le_of_lt hpt_lt_ua)
  have hfd_tul_lt : fdist t (cSucc l) < pos c (cSucc a) - pos c t := by
    rw [← hfd_tua]
    exact hOn.2
  by_cases hlc : l = c
  · subst l
    have hul1 : pos c (cSucc c) = 1 := pos_cSucc_self hL c
    have hua_lt : pos c (cSucc c) < pos c t ∨ pos c t = pos c (cSucc c) := by
      rw [hul1]
      omega
    rcases hua_lt with hlt | heq
    · have hwrap : fdist t (cSucc c) = L - pos c t + 1 := by
        have h := fdist_eq_wrap_of_pos_gt c t (cSucc c) (by simpa [pos] using hlt)
        rw [hul1] at h
        omega
      rw [hwrap] at hfd_tul_lt
      omega
    · have ht_eq : t = cSucc c := pos_injective c (by simpa [pos] using heq)
      rw [ht_eq] at hOn
      have h0 : fdist (cSucc c) (cSucc c) = 0 := fdist_eq_zero_iff.mpr rfl
      have hpos0 := hOn.1
      rw [h0] at hpos0
      exact Nat.lt_irrefl 0 hpos0
  · have hmin : fdist c d ≤ pos c l := by
      simpa [pos] using hcd.min hl hlc
    have hpd : pos c d = fdist c d := rfl
    have hul_gt_t : pos c t < pos c (cSucc l) := by
      rw [hpos_ul]
      omega
    have hfd_tul : fdist t (cSucc l) = pos c (cSucc l) - pos c t :=
      fdist_eq_sub_of_pos_le c t (cSucc l) (le_of_lt hul_gt_t)
    rw [hfd_tul, hpos_ul, hpos_ua] at hfd_tul_lt
    have hda_le : pos c a ≤ pos c l := by
      by_cases hla : l = a
      · rw [hla]
      · have hdl_le : fdist d a ≤ fdist d l := hda.min hl hld
        have hle_a : pos c d ≤ pos c a := by
          simpa [pos] using hcd.min hda.att_b (Ne.symm hca)
        have hle_l : pos c d ≤ pos c l := by
          simpa [pos] using hmin
        have hfd_da : fdist d a = pos c a - pos c d :=
          fdist_eq_sub_of_pos_le c d a hle_a
        have hfd_dl : fdist d l = pos c l - pos c d :=
          fdist_eq_sub_of_pos_le c d l hle_l
        rw [hfd_da, hfd_dl] at hdl_le
        omega
    omega

/-- In Case I, `cPred f` never lies on the open cycle arc from `u_d` to `u_a`
when `e ≠ d` and `e,f` are consecutive attachments. -/
lemma not_onOpen_u_d_to_u_a_cPred_f {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {d a e f : Fin L}
    (hda : IsNextAtt G cyc H d a) (hef : IsNextAtt G cyc H e f) (hed : e ≠ d) :
    ¬ OnOpen (cSucc d) (cSucc a) (cPred f) := by
  intro hOn
  have hL : 3 ≤ L := hmax.1.1
  have hd_att : AttIdx G cyc H d := hda.att_a
  have hf_att : AttIdx G cyc H f := hef.att_b
  have he_att : AttIdx G cyc H e := hef.att_a
  have hpos_ud : pos d (cSucc d) = 1 := pos_cSucc_self hL d
  have hpos_ua : pos d (cSucc a) = pos d a + 1 :=
    (pos_cSucc_att hmax hconn hdisj hd_att hda.att_b).1
  have hua_le : pos d (cSucc a) ≤ L - 1 :=
    (pos_cSucc_att hmax hconn hdisj hd_att hda.att_b).2
  have hA_bound : fdist d a ≤ L - 2 := by
    exact (att_fdist_bounds hmax hconn hdisj hd_att hda.att_b hda.ne).2
  have hfd_ud_ua : fdist (cSucc d) (cSucc a) = pos d (cSucc a) - 1 := by
    have hle : pos d (cSucc d) ≤ pos d (cSucc a) := by
      rw [hpos_ud, hpos_ua]
      have h2 : 2 ≤ fdist d a := hda.fdist_ge_two hmax hconn hdisj
      omega
    have h := fdist_eq_sub_of_pos_le d (cSucc d) (cSucc a) hle
    rw [hpos_ud] at h
    exact h
  have hOn' : 0 < fdist (cSucc d) (cPred f) ∧
      fdist (cSucc d) (cPred f) < pos d (cSucc a) - 1 := by
    refine ⟨hOn.1, ?_⟩
    rw [← hfd_ud_ua]
    exact hOn.2
  have hf_ne_a : f ≠ a := by
    intro hfa
    have hleft := nextAtt_left_unique hda (by simpa [hfa] using hef)
    exact hed hleft.symm
  by_cases hfd : f = d
  · subst f
    have hpos_cp : pos d (cPred d) = L - 1 := pos_cPred_self hL d
    have hwrap : fdist (cSucc d) (cPred d) = L - 2 := by
      have hle : pos d (cSucc d) ≤ pos d (cPred d) := by
        rw [hpos_cp, hpos_ud]
        omega
      have h := fdist_eq_sub_of_pos_le d (cSucc d) (cPred d) hle
      rw [hpos_cp, hpos_ud] at h
      omega
    rw [hwrap] at hOn'
    have hUL := hua_le
    omega
  · have hminf : pos d a ≤ pos d f := by
      simpa [pos] using hda.min hf_att hfd
    have hpos_f_gt : pos d a < pos d f := by
      refine lt_of_le_of_ne hminf ?_
      intro heq
      have hfa : f = a := by
        calc f = (next^[fdist d f]) d := (next_iter_fdist d f).symm
          _ = (next^[fdist d a]) d := by
            rw [show fdist d f = fdist d a from heq.symm]
          _ = a := next_iter_fdist d a
      exact hf_ne_a hfa
    have hf_ge : 2 ≤ fdist a f := by
      exact (att_fdist_bounds hmax hconn hdisj hda.att_b hf_att hf_ne_a.symm).1
    have hpos_f_ge : pos d f ≥ pos d a + 2 := by
      have hle_af : pos d a ≤ pos d f := le_of_lt hpos_f_gt
      have hfd_af : fdist a f = pos d f - pos d a :=
        fdist_eq_sub_of_pos_le d a f hle_af
      omega
    have hd_ne_f : d ≠ f := Ne.symm hfd
    have hpos_cp : pos d (cPred f) = pos d f - 1 := by
      have h := pos_cPred_of_ne (base := d) (a := f) hd_ne_f
      simpa [pos] using h
    have hpos_cp_ge : pos d a + 1 ≤ pos d (cPred f) := by omega
    have hpos_cp_ge2 : 2 ≤ pos d (cPred f) := by
      have h2 : 2 ≤ pos d a := hda.fdist_ge_two hmax hconn hdisj
      omega
    have hle : pos d (cSucc d) ≤ pos d (cPred f) := by
      rw [hpos_ud]
      omega
    have hfd_cp : fdist (cSucc d) (cPred f) = pos d (cPred f) - 1 := by
      have h := fdist_eq_sub_of_pos_le d (cSucc d) (cPred f) hle
      rw [hpos_ud] at h
      exact h
    rw [hfd_cp] at hOn'
    have hua := hpos_ua
    omega

/-- In Case I, the endpoint `y` of the arc from `u_d` cannot be the
predecessor `w_f = cPred f` of the segment end. -/
lemma caseI_ne_cPred_f {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {d a e f y : Fin L}
    (hda : IsNextAtt G cyc H d a) (hef : IsNextAtt G cyc H e f) (hed : e ≠ d)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc d))
    (B0 : Arc G cyc H (cyc (cSucc d)) (cyc y)) :
    y ≠ cPred f := by
  intro hy
  have hL : 3 ≤ L := hmax.1.1
  have hfa : f ≠ a := by
    intro hfa
    have h_eq := nextAtt_left_unique hda (by simpa [hfa] using hef)
    exact hed h_eq.symm
  have h_i1j1 : cSucc a ≠ d := by
    intro h
    exact false_of_att_consec hmax hconn hdisj hda.att_b
      (by rw [h]; exact hda.att_a)
  have h_j1i2 : cSucc a ≠ cSucc d := by
    intro h
    exact hda.ne (cSucc_injective h).symm
  have h_i1j2 : cPred f ≠ d := by
    intro hpc
    have hf_eq : f = cSucc d := by
      have := congrArg cSucc hpc
      simpa [cSucc_cPred] using this
    exact false_of_att_consec hmax hconn hdisj hda.att_a
      (by rw [← hf_eq]; exact hef.att_b)
  have h_j2i2 : cPred f ≠ cSucc d := by
    intro hpc
    by_cases hfd : f = d
    · subst f
      have hp := congrArg (pos d) hpc
      rw [pos_cPred_self hL d, pos_cSucc_self hL d] at hp
      omega
    · have hf_eq : f = cSucc (cSucc d) := by
        have := congrArg cSucc hpc
        simpa [cSucc_cPred] using this
      have hp1 : pos d (cSucc d) = 1 := pos_cSucc_self hL d
      have hp2 : pos d (cSucc (cSucc d)) = 2 := by
        have h := pos_cSucc_of_lt hL (base := d) (t := cSucc d) (by rw [hp1]; omega)
        rw [hp1] at h
        exact h
      have hfdist : fdist d f = 2 := by
        rw [hf_eq]
        simpa [pos] using hp2
      have hle : fdist d a ≤ fdist d f := hda.min hef.att_b hfd
      have hge : 2 ≤ fdist d a := hda.fdist_ge_two hmax hconn hdisj
      have heq : fdist d a = fdist d f := by omega
      have haf : a = f := by
        calc a = (next^[fdist d a]) d := (next_iter_fdist d a).symm
          _ = (next^[fdist d f]) d := by rw [heq]
          _ = f := next_iter_fdist d f
      exact hfa haf.symm
  have h_j12 : cSucc a ≠ cPred f := by
    intro heq
    have hyU : y = cSucc a := hy.trans heq.symm
    have B0' : Arc G cyc H (cyc (cSucc d)) (cyc (cSucc a)) := by
      simpa [hyU] using B0
    exact no_arc_USucc_distinct hmax hconn hdisj hda.ne hda.att_a hda.att_b B0'
  have B0' : Arc G cyc H (cyc (cSucc d)) (cyc (cPred f)) := by
    simpa [hy] using B0
  have hUW := lemma2_UW hmax hconn hdisj (i1 := d) (i2 := cSucc d)
    (j1 := cSucc a) (j2 := cPred f) rfl
    ⟨a, hda.att_b, rfl⟩ ⟨f, hef.att_b, rfl⟩
    h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 B.symm B0'
  exact not_onOpen_u_d_to_u_a_cPred_f hmax hconn hdisj hda hef hed hUW

end ProofGen.Conjecture199.BJCompLemma11
