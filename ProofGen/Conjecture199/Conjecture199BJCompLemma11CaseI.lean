import ProofGen.Conjecture199.Conjecture199BJCompLemma11
import ProofGen.Conjecture199.Conjecture199BJCompAlphaKit
import ProofGen.Conjecture199.Conjecture199BJCompLemma6
import ProofGen.Conjecture199.Conjecture199BJCompLemma14

/-!
# WOWII Conjecture 199 - Bigalke-Jung Lemma 11, Case I (Module #76, stage 1)

Stage 1: position order facts (from the base attachment `a`, whose successor
segment is `L_1` and whose predecessor segment starts at `d`) and the adjacency
step for Lemma 11 Case I: if `y` is the last vertex of the open segment
`L_k = C(e,f)` joined to `u_d` by an arc, then the successor `y^+` is adjacent
to some `u_l` with `l ≠ e` and `l ≠ d`.

The spanning-chain contradiction (Case I proper) is added in stage 2.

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

namespace ProofGen.Conjecture199.BJCompLemma11CaseI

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
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJCompAlphaKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every attachment lies at cyclic position at most that of `d` (the last
attachment before `a`) when measured from `a`. -/
lemma pos_att_le_d {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a d t : Fin L} (hda : IsNextAtt G cyc H d a)
    (ht : AttIdx G cyc H t) : pos a t ≤ pos a d := by
  by_contra hlt
  push_neg at hlt
  have htd : t ≠ d := by
    intro hEq
    rw [hEq] at hlt
    exact lt_irrefl _ hlt
  have hta : t ≠ a := by
    intro hEq
    rw [hEq, pos_self] at hlt
    exact Nat.not_succ_le_zero _ hlt
  have hfd1 : fdist t d = L - pos a t + pos a d :=
    fdist_eq_wrap_of_pos_gt a t d hlt
  have hfd2 : fdist d t + fdist t d = L :=
    fdist_add_fdist_eq (Ne.symm htd)
  have hmin : fdist d a ≤ fdist d t := hda.min ht htd
  have hfd3 : fdist d a = L - pos a d := by
    have hpos : 0 < pos a d := pos_lt_pos_of_ne (Ne.symm hda.ne)
    have h := fdist_eq_wrap_of_pos_gt a d a (by rw [pos_self]; exact hpos)
    simpa [pos_self] using h
  have hlt1 : pos a t < L := pos_lt a t
  have hlt2 : pos a d < L := pos_lt a d
  omega

/-- If `pos base s ≤ pos base t` then the forward distance `s → t` is the
difference of the positions (no wrap). -/
lemma pos_eq_add_fdist_of_le {L : ℕ} {base s t : Fin L}
    (h : pos base s ≤ pos base t) :
    pos base t = pos base s + fdist s t := by
  have hnextL : (ProofGen.Conjecture199.next^[L]) base = base := by
    apply Fin.ext
    rw [next_iter_val, Nat.add_mod_right, Nat.mod_eq_of_lt base.isLt]
  have hiter : (ProofGen.Conjecture199.next^[pos base s + fdist s t]) base = t := by
    have e1 : (ProofGen.Conjecture199.next^[fdist base s]) base = s :=
      next_iter_fdist base s
    have e2 : (ProofGen.Conjecture199.next^[fdist s t]) s = t :=
      next_iter_fdist s t
    calc (ProofGen.Conjecture199.next^[pos base s + fdist s t]) base
        = (ProofGen.Conjecture199.next^[fdist s t])
            ((ProofGen.Conjecture199.next^[fdist base s]) base) := by
          have epos : pos base s = fdist base s := rfl
          rw [Nat.add_comm, Function.iterate_add_apply, epos]
      _ = t := by rw [e1, e2]
  have hsum_lt : pos base s + fdist s t < L := by
    by_contra hge
    push_neg at hge
    have hsub : (ProofGen.Conjecture199.next^[pos base s + fdist s t - L]) base = t := by
      have hsplit : pos base s + fdist s t - L + L = pos base s + fdist s t := by
        omega
      calc (ProofGen.Conjecture199.next^[pos base s + fdist s t - L]) base
          = (ProofGen.Conjecture199.next^[pos base s + fdist s t]) base := by
            conv_rhs => rw [← hsplit]
            rw [Function.iterate_add_apply, hnextL]
        _ = t := hiter
    have hs1 : pos base s + fdist s t - L < L := by
      have h1 := pos_lt base s
      have h2 := fdist_lt s t
      omega
    have heq : pos base s + fdist s t - L = fdist base t := by
      have h3 : (ProofGen.Conjecture199.next^[pos base s + fdist s t - L]) base =
          (ProofGen.Conjecture199.next^[fdist base t]) base := by
        rw [hsub, next_iter_fdist]
      exact (next_iter_eq_iff hs1 (fdist_lt base t)).mp h3
    have hpos_eq : pos base t = fdist base t := rfl
    have h1 := pos_lt base s
    have h2 := fdist_lt s t
    omega
  have heq : pos base s + fdist s t = fdist base t := by
    have h3 : (ProofGen.Conjecture199.next^[pos base s + fdist s t]) base =
        (ProofGen.Conjecture199.next^[fdist base t]) base := by
      rw [hiter, next_iter_fdist]
    exact (next_iter_eq_iff hsum_lt (fdist_lt base t)).mp h3
  have hpos_eq : pos base t = fdist base t := rfl
  omega

/-- The segment start `e` lies at position at most that of its successor `f`
when measured from the base attachment `a` (the successor segment's start). -/
lemma pos_e_le_f {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a d e f : Fin L} (hda : IsNextAtt G cyc H d a)
    (hef : IsNextAtt G cyc H e f) (hed : e ≠ d) :
    pos a e ≤ pos a f := by
  by_cases hea : e = a
  · rw [hea, pos_self]
    exact Nat.zero_le _
  by_contra hlt
  push_neg at hlt
  have hfa : f ≠ a := by
    intro hf
    have hef2 : IsNextAtt G cyc H e a := hf ▸ hef
    exact hed (nextAtt_left_unique hda hef2).symm
  have hpos_e : 0 < pos a e := pos_lt_pos_of_ne (Ne.symm hea)
  have hpos_f : 0 < pos a f := pos_lt_pos_of_ne (Ne.symm hfa)
  have hfd1 : fdist e f = L - pos a e + pos a f :=
    fdist_eq_wrap_of_pos_gt a e f hlt
  have hmin : fdist e f ≤ fdist e a :=
    hef.min hda.att_b (Ne.symm hea)
  have hfd2 : fdist e a = L - pos a e := by
    have h := fdist_eq_wrap_of_pos_gt a e a (by rw [pos_self]; exact hpos_e)
    simpa [pos_self] using h
  have hlt1 : pos a e < L := pos_lt a e
  have hlt2 : pos a f < L := pos_lt a f
  omega

/-- A point `y` of the open segment `(e,f)` lies strictly between `e` and `f`
in base-`a` positions. -/
lemma pos_e_lt_y_lt_f {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a d e f y : Fin L} (hda : IsNextAtt G cyc H d a)
    (hef : IsNextAtt G cyc H e f) (hed : e ≠ d)
    (hy : OnOpen e f y) :
    pos a e < pos a y ∧ pos a y < pos a f := by
  have hef_le : pos a e ≤ pos a f := pos_e_le_f hda hef hed
  have hpos_eq_f : pos a f = pos a e + fdist e f :=
    pos_eq_add_fdist_of_le hef_le
  have hpos_f_lt : pos a f < L := pos_lt a f
  have hpos_y_lt : pos a y < L := pos_lt a y
  obtain ⟨hpos1, hpos2⟩ := hy
  have hgle : pos a e ≤ pos a y := by
    by_contra hlt
    push_neg at hlt
    have hwrap : fdist e y = L - pos a e + pos a y :=
      fdist_eq_wrap_of_pos_gt a e y hlt
    omega
  have hposy : pos a y = pos a e + fdist e y := pos_eq_add_fdist_of_le hgle
  constructor <;> omega

/-- If `y` lies in the open segment `(e,f)` and `y ≠ w_f`, then `y^+` also lies
in the open segment. -/
lemma onOpen_succ_of_ne {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    {e f y : Fin L} (hef : IsNextAtt G cyc H e f)
    (hy : OnOpen e f y) (hyw : y ≠ cPred f) :
    OnOpen e f (cSucc y) := by
  have hcy_ne_e : cSucc y ≠ e := by
    intro hEq
    have hy_eq : y = cPred e := by
      have h := congrArg cPred hEq
      simpa [cPred_cSucc] using h
    have hpos : pos e y = L - 1 := by
      rw [hy_eq]
      exact pos_cPred_self hmax.1.1 e
    have h1 : fdist e y < fdist e f := hy.2
    have h2 : fdist e f < L := fdist_lt e f
    have h3 : pos e y = fdist e y := rfl
    omega
  have hsucc : fdist e (cSucc y) = fdist e y + 1 := by
    have h := pos_cSucc_of_ne (base := e) (a := y) hcy_ne_e
    exact h
  have hcpred : fdist e (cPred f) = fdist e f - 1 := by
    have h := pos_cPred_of_ne (base := e) (a := f) hef.ne
    exact h
  have hne1 : fdist e y ≠ fdist e f - 1 := by
    intro hEq
    apply hyw
    apply pos_injective e
    rw [← hcpred] at hEq
    exact hEq
  have hlt : fdist e f < L := fdist_lt e f
  obtain ⟨hy1, hy2⟩ := hy
  exact ⟨by omega, by omega⟩

/-- **Adjacency step for Lemma 11 Case I:** the successor `y^+` of the maximal
arc target `y ∥ L_k` is adjacent to some `u_l` with `l ≠ e` and `l ≠ d`. -/
lemma exists_adj_succ_y {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a d e f y : Fin L}
    (hda : IsNextAtt G cyc H d a) (hef : IsNextAtt G cyc H e f) (hed : e ≠ d)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy : OnOpen e f y) (hy1 : OnOpen e f (cSucc y))
    (hmax_y : ∀ t : Fin L, OnOpen e f t →
      Nonempty (Arc G cyc H (cyc (cSucc d)) (cyc t)) → fdist e t ≤ fdist e y) :
    ∃ l : Fin L, AttIdx G cyc H l ∧ l ≠ d ∧
      G.Adj (cyc (cSucc y)) (cyc (cSucc l)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd_att : AttIdx G cyc H d := hda.att_a
  have he_att : AttIdx G cyc H e := hef.att_a
  obtain ⟨h0, hh0H, _⟩ := hd_att
  -- successor distance fact, used for the maximality contradiction
  have hsucc : fdist e (cSucc y) = fdist e y + 1 := by
    have hcy_ne_e : cSucc y ≠ e := by
      intro hEq
      have hy_eq : y = cPred e := by
        have h := congrArg cPred hEq
        simpa [cPred_cSucc] using h
      have hpos : pos e y = L - 1 := by
        rw [hy_eq]
        exact pos_cPred_self hmax.1.1 e
      have h1 : fdist e y < fdist e f := hy.2
      have h2 : fdist e f < L := fdist_lt e f
      have h3 : pos e y = fdist e y := rfl
      omega
    have h := pos_cSucc_of_ne (base := e) (a := y) hcy_ne_e
    exact h
  have h0_notin : h0 ∉ USucc G cyc H := by
    intro hm
    rw [mem_USucc] at hm
    obtain ⟨i, _, hEq⟩ := hm
    exact hdisj h0 hh0H (cSucc i) hEq.symm
  have hx_notin_USucc : cyc (cSucc y) ∉ USucc G cyc H := by
    intro hm
    rw [mem_USucc] at hm
    obtain ⟨j, hj, hEq⟩ := hm
    have hjy : j = y := cSucc_injective (hcyc hEq)
    subst hjy
    exact hef.not_att_of_onOpen hy hj
  have hxS : cyc (cSucc y) ∉ insert h0 (USucc G cyc H) := by
    intro hm
    rw [Finset.mem_insert] at hm
    rcases hm with h1 | h1
    · exact hdisj h0 hh0H (cSucc y) h1.symm
    · exact hx_notin_USucc h1
  have hcardS : (insert h0 (USucc G cyc H)).card = (AttSet G cyc H).card + 1 := by
    rw [Finset.card_insert_of_notMem h0_notin, card_USucc_eq_AttSet hcyc]
  obtain ⟨z, hzS, hadj⟩ := exists_adj_of_alphaLe_of_notMem_of_indep halpha
    (comp_S1_indep hmax hconn hdisj hh0H) hcardS hxS
  rw [Finset.mem_insert] at hzS
  rcases hzS with hz_eq | hzU
  · rw [hz_eq] at hadj
    exact (hef.not_att_of_onOpen hy1 ⟨h0, hh0H, hadj⟩).elim
  · rw [mem_USucc] at hzU
    obtain ⟨l, hl_att, hl_eq⟩ := hzU
    refine ⟨l, hl_att, ?_, ?_⟩
    · intro hld
      subst hld
      rw [← hl_eq] at hadj
      have hle := hmax_y (cSucc y) hy1 ⟨(Arc.of_adj hadj).symm⟩
      omega
    · rwa [← hl_eq] at hadj

/-- **Lemma 2(1) positioning for Lemma 11 Case I:** `u_l` lies on the open
cycle arc from `y^+` to `u_d`.  Requires `2 ≤ fdist e y` so that the degenerate
endpoint identification `cSucc l = y` is excluded. -/
lemma onOpen_succ_y_succ_d_succ_l {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a d e f y l : Fin L}
    (hda : IsNextAtt G cyc H d a) (hef : IsNextAtt G cyc H e f) (hed : e ≠ d)
    (hy : OnOpen e f y) (hfdist : 2 ≤ fdist e y)
    (B0 : Arc G cyc H (cyc (cSucc d)) (cyc y))
    (hl_att : AttIdx G cyc H l) (hld : l ≠ d)
    (hadj : G.Adj (cyc (cSucc y)) (cyc (cSucc l))) :
    OnOpen (cSucc y) (cSucc d) (cSucc l) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd_att : AttIdx G cyc H d := hda.att_a
  obtain ⟨hpos_e_lt, hpos_y_lt_f⟩ := pos_e_lt_y_lt_f hda hef hed hy
  have hpos_eq_f : pos a f = pos a e + fdist e f :=
    pos_eq_add_fdist_of_le (pos_e_le_f hda hef hed)
  have hpos_eq_y : pos a y = pos a e + fdist e y :=
    pos_eq_add_fdist_of_le (le_of_lt hpos_e_lt)
  have hpos_f_le_d : pos a f ≤ pos a d := pos_att_le_d hda hef.att_b
  have hpos_succ_d : pos a (cSucc d) = pos a d + 1 :=
    (pos_cSucc_att hmax hconn hdisj hda.att_b hd_att).1
  have h_i1j1 : cSucc d ≠ y := by
    intro hEq
    have hp1 : pos a (cSucc d) = pos a y := by rw [hEq]
    omega
  have h_j1i2 : cSucc d ≠ cSucc y := by
    intro hEq
    have hdy : d = y := cSucc_injective hEq
    subst hdy
    have hle := hef.min hd_att (Ne.symm hed)
    omega
  have h_i1j2 : cSucc l ≠ y := by
    intro hEq
    have hl_eq : l = cPred y := by
      have h := congrArg cPred hEq
      simpa [cPred_cSucc] using h
    have hye : y ≠ e := by
      intro hEq2
      have h1 := hy.1
      rw [hEq2] at h1
      have h0 : fdist e e = 0 := fdist_eq_zero_iff.mpr rfl
      omega
    have hfd : fdist e l = fdist e y - 1 := by
      have h := pos_cPred_of_ne (base := e) (a := y) (Ne.symm hye)
      rw [hl_eq]
      exact h
    have hOn : OnOpen e f l := ⟨by omega, by omega⟩
    exact hef.not_att_of_onOpen hOn hl_att
  have h_j2i2 : cSucc l ≠ cSucc y := by
    intro hEq
    have hly : l = y := cSucc_injective hEq
    subst hly
    exact hef.not_att_of_onOpen hy hl_att
  have h_j12 : cSucc d ≠ cSucc l := by
    intro hEq
    exact hld (cSucc_injective hEq).symm
  exact lemma2_UU hmax hconn hdisj rfl ⟨d, hd_att, rfl⟩ ⟨l, hl_att, rfl⟩
    h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 B0.symm (Arc.of_adj hadj)

/-- Base-`a` positions in Lemma 11 Case I: `pos a y^+ < pos a u_l < pos a u_d`. -/
lemma pos_succ_l_between {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a d e f y l : Fin L}
    (hda : IsNextAtt G cyc H d a) (hef : IsNextAtt G cyc H e f) (hed : e ≠ d)
    (hy : OnOpen e f y)
    (hl_att : AttIdx G cyc H l)
    (hOn : OnOpen (cSucc y) (cSucc d) (cSucc l)) :
    pos a (cSucc y) < pos a (cSucc l) ∧ pos a (cSucc l) < pos a (cSucc d) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  obtain ⟨hpos_e_lt, hpos_y_lt_f⟩ := pos_e_lt_y_lt_f hda hef hed hy
  have hpos_succ_d : pos a (cSucc d) = pos a d + 1 :=
    (pos_cSucc_att hmax hconn hdisj hda.att_b hda.att_a).1
  have hpos_succ_l : pos a (cSucc l) = pos a l + 1 :=
    (pos_cSucc_att hmax hconn hdisj hda.att_b hl_att).1
  have hya : y ≠ a := by
    intro hEq
    have h1 : pos a y = 0 := by rw [hEq, pos_self]
    omega
  have hcy_ne_a : cSucc y ≠ a := by
    intro hEq
    have hy_eq : y = cPred a := by
      have h := congrArg cPred hEq
      simpa [cPred_cSucc] using h
    have hpos : pos a y = L - 1 := by
      rw [hy_eq]
      exact pos_cPred_self hmax.1.1 a
    have hlt := pos_lt a f
    omega
  have hpos_succ_y : pos a (cSucc y) = pos a y + 1 :=
    pos_cSucc_of_ne (base := a) (a := y) hcy_ne_a
  have hle_cd : pos a (cSucc y) ≤ pos a (cSucc d) := by
    have h1 : pos a f ≤ pos a d := pos_att_le_d hda hef.att_b
    omega
  have hle_cl : pos a (cSucc y) ≤ pos a (cSucc l) := by
    by_contra hlt
    push_neg at hlt
    have hwrap : fdist (cSucc y) (cSucc l) =
        L - pos a (cSucc y) + pos a (cSucc l) :=
      fdist_eq_wrap_of_pos_gt a (cSucc y) (cSucc l) hlt
    have hfd_cd : fdist (cSucc y) (cSucc d) =
        pos a (cSucc d) - pos a (cSucc y) := by
      have h := pos_eq_add_fdist_of_le hle_cd
      omega
    have hltL : pos a (cSucc d) < L := pos_lt a (cSucc d)
    have hlt2 := hOn.2
    omega
  have hfd1 : fdist (cSucc y) (cSucc l) =
      pos a (cSucc l) - pos a (cSucc y) := by
    have h := pos_eq_add_fdist_of_le hle_cl
    omega
  have hfd2 : fdist (cSucc y) (cSucc d) =
      pos a (cSucc d) - pos a (cSucc y) := by
    have h := pos_eq_add_fdist_of_le hle_cd
    omega
  have hpos1 := hOn.1
  have hpos2 := hOn.2
  constructor <;> omega

/-- **Bigalke–Jung Lemma 11, Case I:** the maximal endpoint `x` of the arc from
`u_a` on `C(w_d, d]` cannot be `d` itself.  The seven-piece chain
`C^-[v_l,y^+]`, edge `y^+ u_l`, `C[u_l,d]`, `B.symm`, `C[u_a,y]`, `B0.symm`,
`C[u_d,a]`, closed by an `H`-path `W[a,H,l]`, is a cycle longer than `C`. -/
theorem lemma11_caseI {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a d e f y : Fin L}
    (hda : IsNextAtt G cyc H d a) (hef : IsNextAtt G cyc H e f) (hed : e ≠ d)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy : OnOpen e f y) (hfdist : 2 ≤ fdist e y)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc d))
    (B0 : Arc G cyc H (cyc (cSucc d)) (cyc y))
    (hmax_y : ∀ t : Fin L, OnOpen e f t →
      Nonempty (Arc G cyc H (cyc (cSucc d)) (cyc t)) → fdist e t ≤ fdist e y) :
    False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hd_att : AttIdx G cyc H d := hda.att_a
  have ha_att : AttIdx G cyc H a := hda.att_b
  have hyw : y ≠ cPred f := caseI_ne_cPred_f hmax hconn hdisj hda hef hed B B0
  have hy1 : OnOpen e f (cSucc y) := onOpen_succ_of_ne hmax hef hy hyw
  obtain ⟨l, hl_att, hld, hadj⟩ :=
    exists_adj_succ_y hmax hconn hdisj hda hef hed halpha hy hy1 hmax_y
  have hOn := onOpen_succ_y_succ_d_succ_l hmax hconn hdisj hda hef hed hy hfdist
    B0 hl_att hld hadj
  obtain ⟨hbet1, hbet2⟩ :=
    pos_succ_l_between hmax hconn hdisj hda hef hed hy hl_att hOn
  obtain ⟨hpos_e_y, hpos_y_f⟩ := pos_e_lt_y_lt_f hda hef hed hy
  -- position facts (base `a`)
  have hpos_succ_d : pos a (cSucc d) = pos a d + 1 :=
    (pos_cSucc_att hmax hconn hdisj ha_att hd_att).1
  have hpos_succ_l : pos a (cSucc l) = pos a l + 1 :=
    (pos_cSucc_att hmax hconn hdisj ha_att hl_att).1
  have hpos_succ_a : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hpos_aa : pos a a = 0 := pos_self a
  have hya : y ≠ a := by
    intro hEq
    have h1 : pos a y = 0 := by rw [hEq, pos_self]
    omega
  have hcy_ne_a : cSucc y ≠ a := by
    intro hEq
    have hy_eq : y = cPred a := by
      have h := congrArg cPred hEq
      simpa [cPred_cSucc] using h
    have hpos : pos a y = L - 1 := by
      rw [hy_eq]
      exact pos_cPred_self hL a
    have hlt := pos_lt a f
    omega
  have hpos_succ_y : pos a (cSucc y) = pos a y + 1 :=
    pos_cSucc_of_ne (base := a) (a := y) hcy_ne_a
  have hl_ne_a : l ≠ a := by
    intro hEq
    have hp : pos a (cSucc l) = 1 := by rw [hEq]; exact hpos_succ_a
    omega
  have hpos_d_pos : 0 < pos a d := pos_lt_pos_of_ne (Ne.symm hda.ne)
  have hpos_y_pos : 0 < pos a y := by omega
  have hpos_l_le_d : pos a l ≤ pos a d := pos_att_le_d hda hl_att
  have hpos_f_le_d : pos a f ≤ pos a d := pos_att_le_d hda hef.att_b
  have hpos_l_gt_y : pos a y < pos a l := by omega
  -- the seven pieces
  set W1 : G.Walk (cyc l) (cyc (cSucc y)) :=
    (cycSegWalk hc (cSucc y) l).reverse with hW1def
  set W1b : G.Walk (cyc (cSucc y)) (cyc (cSucc l)) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hadj).p with hW1bdef
  set W2 : G.Walk (cyc (cSucc l)) (cyc d) :=
    cycSegWalk hc (cSucc l) d with hW2def
  set W3 : G.Walk (cyc d) (cyc (cSucc a)) := B.symm.p with hW3def
  set W4 : G.Walk (cyc (cSucc a)) (cyc y) :=
    cycSegWalk hc (cSucc a) y with hW4def
  set W5 : G.Walk (cyc y) (cyc (cSucc d)) := B0.symm.p with hW5def
  set W6 : G.Walk (cyc (cSucc d)) (cyc a) :=
    cycSegWalk hc (cSucc d) a with hW6def
  have hW1p : W1.IsPath := (cycSegWalk_isPath hc _ _).reverse
  have hW1bp : W1b.IsPath := by
    simpa [hW1bdef] using (Arc.of_adj (G := G) (cyc := cyc) (H := H) hadj).isPath
  have hW2p : W2.IsPath := cycSegWalk_isPath hc _ _
  have hW3p : W3.IsPath := B.symm.isPath
  have hW4p : W4.IsPath := cycSegWalk_isPath hc _ _
  have hW5p : W5.IsPath := B0.symm.isPath
  have hW6p : W6.IsPath := cycSegWalk_isPath hc _ _
  -- tail characterisations
  have hW1 : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
      pos a (cSucc y) ≤ pos a t ∧ pos a t < pos a l := by
    intro t
    have hle : pos a (cSucc y) ≤ pos a l := by omega
    have h := mem_cycSegWalk_reverse_tail_pos_of_le (cyc := cyc) hc (base := a)
      (u := cSucc y) (v := l) (t := t) hle
    simpa [hW1def] using h
  have hW2 : ∀ t : Fin L, cyc t ∈ W2.support.tail ↔
      pos a (cSucc l) < pos a t ∧ pos a t ≤ pos a d := by
    intro t
    have hle : pos a (cSucc l) ≤ pos a d := by omega
    have h := mem_cycSegWalk_tail_pos_of_le (cyc := cyc) hc (base := a)
      (u := cSucc l) (v := d) (t := t) hle
    simpa [hW2def] using h
  have hW4 : ∀ t : Fin L, cyc t ∈ W4.support.tail ↔
      pos a (cSucc a) < pos a t ∧ pos a t ≤ pos a y := by
    intro t
    have hle : pos a (cSucc a) ≤ pos a y := by omega
    have h := mem_cycSegWalk_tail_pos_of_le (cyc := cyc) hc (base := a)
      (u := cSucc a) (v := y) (t := t) hle
    simpa [hW4def] using h
  have hW6 : ∀ t : Fin L, cyc t ∈ W6.support.tail ↔
      pos a (cSucc d) < pos a t ∨ pos a t ≤ pos a a := by
    intro t
    have hlt : pos a a < pos a (cSucc d) := by omega
    have h := mem_cycSegWalk_tail_pos_of_gt (cyc := cyc) hc (base := a)
      (u := cSucc d) (v := a) (t := t) hlt
    simpa [hW6def] using h
  -- tail Cmem facts for the cycle pieces
  have hW1C : ∀ z ∈ W1.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_reverse_tail_mem_Cmem hc _ _ (by simpa [hW1def] using hz)
  have hW2C : ∀ z ∈ W2.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc _ _ (by simpa [hW2def] using hz)
  have hW4C : ∀ z ∈ W4.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc _ _ (by simpa [hW4def] using hz)
  have hW6C : ∀ z ∈ W6.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc _ _ (by simpa [hW6def] using hz)
  -- arc-piece endpoint characterisations
  have hW3C : ∀ {z : V}, z ∈ W3.support.tail → Cmem cyc z → z = cyc (cSucc a) := by
    intro z hz hzC
    exact arc_Cmem_of_mem_tail B.symm ⟨cSucc a, rfl⟩ (by simpa [hW3def] using hz) hzC
  have hW5C : ∀ {z : V}, z ∈ W5.support.tail → Cmem cyc z → z = cyc (cSucc d) := by
    intro z hz hzC
    exact arc_Cmem_of_mem_tail B0.symm ⟨cSucc d, rfl⟩ (by simpa [hW5def] using hz) hzC
  have hW1b_eq : ∀ {z : V}, z ∈ W1b.support.tail → z = cyc (cSucc l) := by
    intro z hz
    have h := (BJCompLemma10.mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H)
      hadj (z := z)).mp (by simpa [hW1bdef] using hz)
    exact h
  -- pairwise tail disjointness: cycle-cycle pairs
  have hd12 : W1.support.tail.Disjoint W2.support.tail :=
    tail_disjoint_of_preds hcyc hW1C hW1 hW2 (fun t h1 h2 => by omega)
  have hd14 : W1.support.tail.Disjoint W4.support.tail :=
    tail_disjoint_of_preds hcyc hW1C hW1 hW4 (fun t h1 h2 => by omega)
  have hd16 : W1.support.tail.Disjoint W6.support.tail :=
    tail_disjoint_of_preds hcyc hW1C hW1 hW6 (fun t h1 h2 => by
      rcases h2 with h2 | h2 <;> omega)
  have hd24 : W2.support.tail.Disjoint W4.support.tail :=
    tail_disjoint_of_preds hcyc hW2C hW2 hW4 (fun t h1 h2 => by omega)
  have hd26 : W2.support.tail.Disjoint W6.support.tail :=
    tail_disjoint_of_preds hcyc hW2C hW2 hW6 (fun t h1 h2 => by
      rcases h2 with h2 | h2 <;> omega)
  have hd46 : W4.support.tail.Disjoint W6.support.tail :=
    tail_disjoint_of_preds hcyc hW4C hW4 hW6 (fun t h1 h2 => by
      rcases h2 with h2 | h2 <;> omega)
  -- pairwise tail disjointness: adjacency-edge pairs
  have hd11b : W1.support.tail.Disjoint W1b.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz1b
    have hz_eq := hW1b_eq hz1b
    subst hz_eq
    have h := (hW1 (cSucc l)).mp hz1
    omega
  have hd1b2 : W1b.support.tail.Disjoint W2.support.tail := by
    rw [List.disjoint_left]
    intro z hz1b hz2
    have hz_eq := hW1b_eq hz1b
    subst hz_eq
    have h := (hW2 (cSucc l)).mp hz2
    omega
  have hd1b3 : W1b.support.tail.Disjoint W3.support.tail := by
    rw [List.disjoint_left]
    intro z hz1b hz3
    have hz_eq := hW1b_eq hz1b
    subst hz_eq
    have heq : cyc (cSucc l) = cyc (cSucc a) := hW3C hz3 ⟨cSucc l, rfl⟩
    exact hl_ne_a (cSucc_injective (hcyc heq))
  have hd1b4 : W1b.support.tail.Disjoint W4.support.tail := by
    rw [List.disjoint_left]
    intro z hz1b hz4
    have hz_eq := hW1b_eq hz1b
    subst hz_eq
    have h := (hW4 (cSucc l)).mp hz4
    omega
  have hd1b5 : W1b.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz1b hz5
    have hz_eq := hW1b_eq hz1b
    subst hz_eq
    have heq : cyc (cSucc l) = cyc (cSucc d) := hW5C hz5 ⟨cSucc l, rfl⟩
    have hp := congrArg (pos a) (hcyc heq)
    omega
  have hd1b6 : W1b.support.tail.Disjoint W6.support.tail := by
    rw [List.disjoint_left]
    intro z hz1b hz6
    have hz_eq := hW1b_eq hz1b
    subst hz_eq
    have h := (hW6 (cSucc l)).mp hz6
    rcases h with h | h <;> omega
  -- pairwise tail disjointness: arc pieces against cycle pieces
  have hd13 : W1.support.tail.Disjoint W3.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz3
    have heq : z = cyc (cSucc a) := hW3C hz3 (hW1C z hz1)
    subst heq
    have h := (hW1 (cSucc a)).mp hz1
    omega
  have hd15 : W1.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz5
    have heq : z = cyc (cSucc d) := hW5C hz5 (hW1C z hz1)
    subst heq
    have h := (hW1 (cSucc d)).mp hz1
    omega
  have hd23 : W2.support.tail.Disjoint W3.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz3
    have heq : z = cyc (cSucc a) := hW3C hz3 (hW2C z hz2)
    subst heq
    have h := (hW2 (cSucc a)).mp hz2
    omega
  have hd25 : W2.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz5
    have heq : z = cyc (cSucc d) := hW5C hz5 (hW2C z hz2)
    subst heq
    have h := (hW2 (cSucc d)).mp hz2
    omega
  have hd34 : W3.support.tail.Disjoint W4.support.tail := by
    rw [List.disjoint_left]
    intro z hz3 hz4
    have heq : z = cyc (cSucc a) := hW3C hz3 (hW4C z hz4)
    subst heq
    have h := (hW4 (cSucc a)).mp hz4
    omega
  have hd36 : W3.support.tail.Disjoint W6.support.tail := by
    rw [List.disjoint_left]
    intro z hz3 hz6
    have heq : z = cyc (cSucc a) := hW3C hz3 (hW6C z hz6)
    subst heq
    have h := (hW6 (cSucc a)).mp hz6
    rcases h with h | h <;> omega
  have hd45 : W4.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz4 hz5
    have heq : z = cyc (cSucc d) := hW5C hz5 (hW4C z hz4)
    subst heq
    have h := (hW4 (cSucc d)).mp hz4
    omega
  have hd56 : W5.support.tail.Disjoint W6.support.tail := by
    rw [List.disjoint_left]
    intro z hz5 hz6
    have heq : z = cyc (cSucc d) := hW5C hz5 (hW6C z hz6)
    subst heq
    have h := (hW6 (cSucc d)).mp hz6
    rcases h with h | h <;> omega
  -- the two arc pieces are disjoint (Lemma 1, U-U case)
  have hd35 : W3.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz3 hz5
    by_cases hzC : Cmem cyc z
    · have e1 : z = cyc (cSucc a) := hW3C hz3 hzC
      have e2 : z = cyc (cSucc d) := hW5C hz5 hzC
      have hp := congrArg (pos a) (hcyc (e1.symm.trans e2))
      omega
    · have hz3' : z ∈ B.symm.p.support.tail := by simpa only [hW3def] using hz3
      have hz5' : z ∈ B0.symm.p.support.tail := by simpa only [hW5def] using hz5
      have hzB : z ∈ B.p.support := by
        have h := List.mem_of_mem_tail hz3'
        simpa [Arc.symm] using h
      have hzB0 : z ∈ B0.p.support := by
        have h := List.mem_of_mem_tail hz5'
        simpa [Arc.symm] using h
      have h1 : z ≠ cyc (cSucc a) := fun he => hzC (he ▸ ⟨cSucc a, rfl⟩)
      have h2 : z ≠ cyc d := fun he => start_not_mem_tail B.symm.isPath (he ▸ hz3')
      have h3 : z ≠ cyc (cSucc d) := fun he => hzC (he ▸ ⟨cSucc d, rfl⟩)
      have h4 : z ≠ cyc y := fun he => start_not_mem_tail B0.symm.isPath (he ▸ hz5')
      exact shared_interior_false_of_USucc_starts hmax hconn hdisj (Ne.symm hda.ne)
        ha_att hd_att B B0 hzB h1 h2 hzB0 h3 h4
  -- assemble the chain
  set C : Chain V G (cyc l) (cyc a) :=
    Chain.cons W1 (Chain.cons W1b (Chain.cons W2 (Chain.cons W3
      (Chain.cons W4 (Chain.cons W5 (Chain.cons W6 (Chain.nil (G := G) (cyc a))))))))
    with hCdef
  have hAll : C.AllPath := ⟨hW1p, hW1bp, hW2p, hW3p, hW4p, hW5p, hW6p, trivial⟩
  have hPair : C.PairTail :=
    BJCompLemma14.chain7_pairTail W1 W1b W2 W3 W4 W5 W6
      hd11b hd12 hd13 hd14 hd15 hd16 hd1b2 hd1b3 hd1b4 hd1b5 hd1b6
      hd23 hd24 hd25 hd26 hd34 hd35 hd36 hd45 hd46 hd56
  have hsnot : cyc l ∉ C.tails.flatten := by
    rw [hCdef, BJCompLemma14.mem_tails7_iff]
    rintro (h | h | h | h | h | h | h)
    · have hh := (hW1 l).mp h
      omega
    · have hz_eq := hW1b_eq h
      have hp := congrArg (pos a) (hcyc hz_eq)
      omega
    · have hh := (hW2 l).mp h
      omega
    · have heq : cyc l = cyc (cSucc a) := hW3C h ⟨l, rfl⟩
      have hp := congrArg (pos a) (hcyc heq)
      omega
    · have hh := (hW4 l).mp h
      omega
    · have heq : cyc l = cyc (cSucc d) := hW5C h ⟨l, rfl⟩
      have hp := congrArg (pos a) (hcyc heq)
      omega
    · have hh := (hW6 l).mp h
      rcases hh with hh | hh
      · omega
      · have h0 : pos a l = 0 := by omega
        exact hl_ne_a (pos_injective a (by rw [hpos_aa]; exact h0))
  have hPpath : C.toWalk.IsPath := Chain.toWalk_isPath_of_pairTail C hAll hPair hsnot
  -- length of the chain walk
  have hlen1 : W1.length = pos a l - pos a (cSucc y) := by
    rw [hW1def, Walk.length_reverse, cycSegWalk_length]
    exact fdist_eq_sub_of_pos_le a (cSucc y) l (by omega)
  have hlen1b : W1b.length = 1 := by simp [hW1bdef, Arc.of_adj]
  have hlen2 : W2.length = pos a d - pos a (cSucc l) := by
    rw [hW2def, cycSegWalk_length]
    exact fdist_eq_sub_of_pos_le a (cSucc l) d (by omega)
  have hlen3 : 1 ≤ W3.length := by
    by_contra hlt
    push_neg at hlt
    have h0 : W3.length = 0 := by omega
    have heq := Walk.eq_of_length_eq_zero h0
    have hd_eq : d = cSucc a := by
      apply pos_injective a
      have h1 : pos a d = pos a (cSucc a) := congrArg (pos a) (hcyc heq)
      rwa [hpos_succ_a] at h1 ⊢
    exact false_of_att_consec hmax hconn hdisj ha_att (by
      rw [← hd_eq]; exact hd_att)
  have hlen4 : W4.length = pos a y - 1 := by
    rw [hW4def, cycSegWalk_length]
    have h := fdist_eq_sub_of_pos_le a (cSucc a) y (by omega)
    omega
  have hlen5 : 1 ≤ W5.length := by
    by_contra hlt
    push_neg at hlt
    have h0 : W5.length = 0 := by omega
    have heq := Walk.eq_of_length_eq_zero h0
    have hp := congrArg (pos a) (hcyc heq)
    omega
  have hlen6 : W6.length = L - pos a (cSucc d) := by
    rw [hW6def, cycSegWalk_length]
    have h := fdist_eq_wrap_of_pos_gt a (cSucc d) a (by rw [pos_self]; omega)
    simpa [pos_self] using h
  have hlenP : C.toWalk.length =
      W1.length + W1b.length + W2.length + W3.length + W4.length +
        W5.length + W6.length := by
    rw [Chain.toWalk_length]
    simp [hCdef, Chain.totalLength, Nat.add_assoc]
  have hPlen_ge : L - 1 ≤ C.toWalk.length := by omega
  -- the closing H-path
  obtain ⟨W, z0, hz0supp, hz0a, hz0l, _⟩ :=
    exists_HPath hcyc hconn hdisj ha_att hl_att (Ne.symm hl_ne_a)
  have hWlen : 2 ≤ W.p.length := HPath.length_ge_two W hz0supp hz0a hz0l
  have hPnoH : ∀ z ∈ C.toWalk.support.tail, z ∉ H := by
    intro z hz hzH
    rw [C.support_tail_toWalk, hCdef, BJCompLemma14.mem_tails7_iff] at hz
    rcases hz with h | h | h | h | h | h | h
    · obtain ⟨t, ht⟩ := hW1C z h
      exact hdisj z hzH t ht.symm
    · have hz_eq : z = cyc (cSucc l) := hW1b_eq h
      exact hdisj z hzH (cSucc l) hz_eq
    · obtain ⟨t, ht⟩ := hW2C z h
      exact hdisj z hzH t ht.symm
    · by_cases hzC : Cmem cyc z
      · have heq : z = cyc (cSucc a) := hW3C h hzC
        exact hdisj z hzH (cSucc a) heq
      · have hzS : z ∈ B.symm.p.support := by
          rw [← hW3def]
          exact List.mem_of_mem_tail h
        have hne1 : z ≠ cyc d := by
          intro he
          apply start_not_mem_tail B.symm.isPath
          rw [← hW3def]
          exact he ▸ h
        have hne2 : z ≠ cyc (cSucc a) := fun he => hzC (he ▸ ⟨cSucc a, rfl⟩)
        exact (B.symm.interior z hzS hne1 hne2).2 hzH
    · obtain ⟨t, ht⟩ := hW4C z h
      exact hdisj z hzH t ht.symm
    · by_cases hzC : Cmem cyc z
      · have heq : z = cyc (cSucc d) := hW5C h hzC
        exact hdisj z hzH (cSucc d) heq
      · have hzS : z ∈ B0.symm.p.support := by
          rw [← hW5def]
          exact List.mem_of_mem_tail h
        have hne1 : z ≠ cyc y := by
          intro he
          apply start_not_mem_tail B0.symm.isPath
          rw [← hW5def]
          exact he ▸ h
        have hne2 : z ≠ cyc (cSucc d) := fun he => hzC (he ▸ ⟨cSucc d, rfl⟩)
        exact (B0.symm.interior z hzS hne1 hne2).2 hzH
    · obtain ⟨t, ht⟩ := hW6C z h
      exact hdisj z hzH t ht.symm
  have hdisjPW : C.toWalk.support.tail.Disjoint W.p.support.tail := by
    rw [List.disjoint_left]
    intro z hzP hzW
    have hzmem : z ∈ W.p.support := List.mem_of_mem_tail hzW
    by_cases hza : z = cyc a
    · exact start_not_mem_tail W.isPath (hza ▸ hzW)
    by_cases hzl : z = cyc l
    · rw [C.support_tail_toWalk, hzl] at hzP
      exact hsnot hzP
    · exact hPnoH z hzP (W.interior_H z hzmem hza hzl)
  have hCycle : (C.toWalk.append W.p).IsCycle :=
    hPpath.isCycle_append W.isPath hdisjPW (Or.inl (by omega))
  have hlt : L < (C.toWalk.append W.p).length := by
    rw [Walk.length_append]
    omega
  exact false_of_cycleWalk_gt hmax hCycle hlt

end ProofGen.Conjecture199.BJCompLemma11CaseI