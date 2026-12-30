import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJCompLemma3
import ProofGen.Conjecture199.Conjecture199BJCompLemma4
import ProofGen.Conjecture199.Conjecture199BJCompLemma4_6
import ProofGen.Conjecture199.Conjecture199BJCompSegments
import ProofGen.Conjecture199.Conjecture199BJArcLemma2
import ProofGen.Conjecture199.Conjecture199BJCompRegime
import ProofGen.Conjecture199.Conjecture199BJCompIndep
import ProofGen.Conjecture199.Conjecture199BJCompCycleKit
import ProofGen.Conjecture199.Conjecture199BJS0S8

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Lemma 6 (Module #49?)

Component-level, arc-faithful formalization of Bigalke–Jung (1979) Lemma 6 and
its symmetric dual Lemma 6'.

For a longest cycle `cyc : Fin L → V`, a connected off-cycle component `H`,
consecutive attachments `a,b` (first segment `L_1 = C[u_a,w_b]`) and
`c,c'` (a segment `L_k = C[u_c,w_{c'}]`, `k ≠ 1`, encoded by `c ≠ a`), with
`u_a = cyc (cSucc a)`, `w_b = cyc (cPred b)`, `u_c = cyc (cSucc c)`,
`w_{c'} = cyc (cPred c')`, and `AlphaLe G (|AttSet| + 1)`:

* **Lemma 6:** if there is an arc from `u_a` to a vertex `cyc y` of `L_k`, then
  `u_a ≠ w_b` and there is an arc from `w_{c'}` to some successor `u_l` lying on
  the closed cycle arc `C[u_{c'}, u_a] = C[u_{k+1}, u_1]`.
* **Lemma 6':** if there is an arc from `w_b` to a vertex `cyc y` of `L_k`, then
  `u_a ≠ w_b` and there is an arc from `u_c` to some predecessor `w_l` lying on
  the closed cycle arc `C[w_b, w_c] = C[w_1, w_{k-1}]`.

The declarations use the existing component arc calculus (`Arc`, `AlphaLe`,
`USucc`, `WPred`, `IsNextAtt`, `lemma2_UU`, `lemma2_WW`, etc.).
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

namespace ProofGen.Conjecture199.BJCompLemma6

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
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Small cyclic-order helpers -/

/-- On a cycle, the two forward distances between distinct indices sum to `L`. -/
lemma fdist_add_fdist_eq {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    fdist i j + fdist j i = L := by
  have hp0 : 0 < fdist i j := fdist_pos_of_ne hij
  have hwrap : fdist j i = L - fdist i j := by
    have hcond : pos i i < pos i j := by
      rw [pos_self]
      simpa [pos] using hp0
    have h' := fdist_eq_wrap_of_pos_gt i j i hcond
    rw [pos_self, Nat.add_zero] at h'
    simpa [pos] using h'
  have hposlt : fdist i j < L := fdist_lt i j
  omega

/-- If `pos base u ≤ pos base v`, membership in the closed forward segment
`C[u,v]` is equivalent to lying between the two base positions. -/
lemma fdist_le_iff_pos_between {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {base u v t : Fin L}
    (huv : pos base u ≤ pos base v) :
    fdist u t ≤ fdist u v ↔ pos base u ≤ pos base t ∧ pos base t ≤ pos base v := by
  have h1 : cyc t ∈ (cycSegWalk hc u v).support ↔ fdist u t ≤ fdist u v :=
    mem_cycSegWalk_iff hc
  have h2 : cyc t ∈ (cycSegWalk hc u v).support ↔
      pos base u ≤ pos base t ∧ pos base t ≤ pos base v :=
    mem_cycSegWalk_of_pos_le hc huv
  exact h1.symm.trans h2

/-- A vertex of the closed segment `C[u,v]` lies between `pos base u` and
`pos base v`. -/
lemma pos_between_of_fdist_le {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {base u v t : Fin L}
    (huv : pos base u ≤ pos base v) (hle : fdist u t ≤ fdist u v) :
    pos base u ≤ pos base t ∧ pos base t ≤ pos base v :=
  (fdist_le_iff_pos_between hc huv).mp hle

/-- The successor of the first endpoint of a segment lies in the open segment. -/
lemma IsNextAtt.succ_onOpen {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b) :
    OnOpen a b (cSucc a) := by
  have hL : 3 ≤ L := hmax.1.1
  have h1 : fdist a (cSucc a) = 1 := by
    simpa [pos] using pos_cSucc_self hL a
  have hd : 2 ≤ fdist a b := hnext.fdist_ge_two hmax hconn hdisj
  exact ⟨by omega, by omega⟩

/-- The predecessor of the second endpoint of a segment lies in the open segment. -/
lemma IsNextAtt.pred_onOpen {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b) :
    OnOpen a b (cPred b) := by
  have hd : 2 ≤ fdist a b := hnext.fdist_ge_two hmax hconn hdisj
  have hp : fdist a (cPred b) = fdist a b - 1 := by
    simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  exact ⟨by omega, by omega⟩

/-- Open segments between two distinct consecutive-attachment intervals are
disjoint. -/
lemma onOpen_disjoint_of_next {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' t : Fin L}
    (ha : IsNextAtt G cyc H a b)
    (hc : IsNextAtt G cyc H c c') (hca : c ≠ a) :
    ¬ (OnOpen a b t ∧ OnOpen c c' t) := by
  rintro ⟨h1, h2⟩
  have hp0 : 0 < fdist a t := h1.1
  have hmin : fdist a b ≤ fdist a c := ha.min hc.att_a hca
  have hpc_lt : fdist a t < fdist a c := lt_of_lt_of_le h1.2 hmin
  have hpos_cond : pos a t < pos a c := by simpa [pos] using hpc_lt
  have hfd_ct : fdist c t = L - pos a c + pos a t :=
    fdist_eq_wrap_of_pos_gt a c t hpos_cond
  have hpos_t : 0 < pos a t := by simpa [pos] using hp0
  have hpos_c : 0 < pos a c := by
    simpa [pos] using fdist_pos_of_ne (Ne.symm hca)
  have hfd_ca : fdist c a = L - pos a c := by
    have h' := fdist_eq_wrap_of_pos_gt a c a (by rw [pos_self]; exact hpos_c)
    rw [pos_self, Nat.add_zero] at h'
    exact h'
  have hcc_le : fdist c c' ≤ fdist c a := hc.min ha.att_a (Ne.symm hca)
  have h2lt : fdist c t < fdist c c' := h2.2
  have h_ct : fdist c a < fdist c t := by
    rw [hfd_ca, hfd_ct]
    omega
  omega

/-- If `y⁺` lies strictly after `y` in an open segment, then the target arc
starting at `u_{k+1} = cSucc c'` has all its vertices strictly after the open
segment from `c` to `c'`. -/
lemma pos_target_ge_of_next {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a) :
    fdist c (cSucc c') = fdist c c' + 1 ∧
    fdist c c' + 1 ≤ fdist c (cSucc a) ∧
    ∀ t : Fin L, fdist (cSucc c') t ≤ fdist (cSucc c') (cSucc a) →
      fdist c c' < fdist c t := by
  have hL : 3 ≤ L := hmax.1.1
  have hcs_c'_ne_c : cSucc c' ≠ c := by
    intro hEq
    exact false_of_att_consec hmax hconn hdisj hcnext.att_b
      (by simpa [hEq] using hcnext.att_a)
  have hcs_a_ne_c : cSucc a ≠ c := by
    intro hEq
    exact false_of_att_consec hmax hconn hdisj hnext.att_a
      (by simpa [hEq] using hcnext.att_a)
  have hpos_u : fdist c (cSucc c') = fdist c c' + 1 := by
    have h' := pos_cSucc_of_ne (base := c) (a := c') hcs_c'_ne_c
    simpa [pos] using h'
  have hpos_u1 : fdist c (cSucc a) = fdist c a + 1 := by
    have h' := pos_cSucc_of_ne (base := c) (a := a) hcs_a_ne_c
    simpa [pos] using h'
  have hmin : fdist c c' ≤ fdist c a := hcnext.min hnext.att_a (Ne.symm hca)
  have hle : fdist c (cSucc c') ≤ fdist c (cSucc a) := by omega
  refine ⟨hpos_u, by omega, ?_⟩
  intro t hle_t
  have hbetween := (fdist_le_iff_pos_between hmax.1 hle).mp hle_t
  have halt : fdist c (cSucc c') ≤ fdist c t := by
    simpa [pos] using hbetween.1
  omega

/-- An open-segment vertex which is neither the first successor `u_c` nor the
last predecessor `w_{c'}` is a strict interior vertex. -/
lemma inInner_of_onOpen_ne_endpoints {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {c c' y : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H c c') (hy : OnOpen c c' y)
    (hyu : y ≠ cSucc c) (hyw : y ≠ cPred c') : InInner c c' y := by
  have hL : 3 ≤ L := hmax.1.1
  have hd2 : 2 ≤ fdist c c' := hnext.fdist_ge_two hmax hconn hdisj
  have hy0 : 0 < fdist c y := hy.1
  have hyd : fdist c y < fdist c c' := hy.2
  have hcs : pos c (cSucc c) = 1 := pos_cSucc_self hL c
  have hpr : pos c (cPred c') = fdist c c' - 1 :=
    pos_cPred_of_ne (base := c) (a := c') hnext.ne
  have hne1 : fdist c y ≠ 1 := by
    intro he
    apply hyu
    apply pos_injective c
    rw [hcs]
    exact he
  have hne_d1 : fdist c y ≠ fdist c c' - 1 := by
    intro he
    apply hyw
    apply pos_injective c
    calc pos c y = fdist c y := rfl
      _ = fdist c c' - 1 := he
      _ = pos c (cPred c') := hpr.symm
  have hy2 : 2 ≤ fdist c y := by omega
  have hy_le : fdist c y + 2 ≤ fdist c c' := by omega
  have hd4 : 4 ≤ fdist c c' := by omega
  exact ⟨hd4, hy2, hy_le⟩

/-- Two consecutive-attachment intervals have distinct ending attachments:
if `b` follows `a` and `c ≠ a` is another segment start, then its next
attachment `c'` cannot equal `b`. -/
lemma IsNextAtt.end_ne_of_next {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c c' : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a) :
    c' ≠ b := by
  intro hcb
  let p : ℕ := fdist a c
  let d : ℕ := fdist a b
  have hp_pos : 0 < p := fdist_pos_of_ne (Ne.symm hca)
  have hp_lt : p < L := fdist_lt a c
  have hd_pos : 0 < d := hnext.fdist_pos
  have hd_le : d ≤ p := hnext.min hcnext.att_a hca
  have hd_lt : d < p := by
    by_contra hge
    have hdeq : d = p := le_antisymm hd_le (by omega)
    have hbc : b = c := by
      apply pos_injective a
      calc pos a b = fdist a b := rfl
        _ = d := rfl
        _ = p := hdeq
        _ = fdist a c := rfl
        _ = pos a c := rfl
    have hcc' : c = c' := by rw [hcb]; exact hbc.symm
    exact hcnext.ne hcc'
  have hpos_lt : pos a b < pos a c := by
    calc pos a b = fdist a b := rfl
      _ = d := rfl
      _ < p := hd_lt
      _ = fdist a c := rfl
      _ = pos a c := rfl
  have hcb_eq : fdist c b = L - p + d := by
    have h := fdist_eq_wrap_of_pos_gt a c b hpos_lt
    simpa [pos, p, d] using h
  have hca_eq : fdist c a = L - p := by
    have hpos_a : pos a a < pos a c := by
      rw [pos_self]
      simpa [pos, p] using hp_pos
    have h := fdist_eq_wrap_of_pos_gt a c a hpos_a
    rw [pos_self, Nat.add_zero] at h
    simpa [pos, p] using h
  have hle : fdist c c' ≤ fdist c a := hcnext.min hnext.att_a (Ne.symm hca)
  rw [hcb] at hle
  omega

/-- If `s` lies before `t` relative to `base` without wrapping, then any vertex
strictly between `s` and `t` in forward cyclic order lies between their `pos`
coordinates. -/
lemma pos_between_of_onOpen_pos_lt {L : ℕ} {base s t v : Fin L}
    (hs : pos base s < pos base t) (ht : pos base t < L) (h : OnOpen s t v) :
    pos base s < pos base v ∧ pos base v < pos base t := by
  have hfd_st : fdist s t = pos base t - pos base s :=
    fdist_eq_sub_of_pos_le base s t (le_of_lt hs)
  have hslt : pos base s < L := pos_lt base s
  have hvlt : pos base v < L := pos_lt base v
  have h1 : 0 < fdist s v := h.1
  have h2 : fdist s v < pos base t - pos base s := by
    rw [← hfd_st]; exact h.2
  have hpos_sv : pos base s < pos base v := by
    by_contra hnot
    have hle : pos base v ≤ pos base s := by omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hfd : fdist s v = L - pos base s + pos base v :=
        fdist_eq_wrap_of_pos_gt base s v hlt
      omega
    · have hsv : s = v := (pos_injective base heq).symm
      subst v
      rw [fdist_eq_zero_iff.mpr rfl] at h1
      omega
  have hfd_sv : fdist s v = pos base v - pos base s :=
    fdist_eq_sub_of_pos_le base s v (le_of_lt hpos_sv)
  have hpos_vt : pos base v < pos base t := by omega
  exact ⟨hpos_sv, hpos_vt⟩

/-- A non-cycle attachment index with at least one other attachment lies at cyclic
distance at least `2` and at most `L - 2`. -/
lemma att_fdist_bounds {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {c l : Fin L} (hc : AttIdx G cyc H c) (hl : AttIdx G cyc H l) (hne : c ≠ l) :
    2 ≤ fdist c l ∧ fdist c l ≤ L - 2 := by
  have hL : 3 ≤ L := hmax.1.1
  have hpos : 0 < fdist c l := fdist_pos_of_ne hne
  have hlt : fdist c l < L := fdist_lt c l
  have hne1 : fdist c l ≠ 1 := by
    intro hd
    have hnext : (next^[1]) c = l := by simpa [hd] using next_iter_fdist c l
    have hsucc : cSucc c = l := by
      rw [cSucc_eq_next]
      simpa using hnext
    exact false_of_att_consec hmax hconn hdisj hc (by simpa [hsucc] using hl)
  have hneL1 : fdist c l ≠ L - 1 := by
    intro hd
    have hsum : fdist c l + fdist l c = L := fdist_add_fdist_eq hne
    have hlc : fdist l c = 1 := by omega
    have hnext : (next^[1]) l = c := by simpa [hlc] using next_iter_fdist l c
    have hsucc : cSucc l = c := by
      rw [cSucc_eq_next]
      simpa using hnext
    exact false_of_att_consec hmax hconn hdisj hl (by simpa [hsucc] using hc)
  omega

/-- Advancing an attachment vertex adds one to its cyclic position relative to
any base attachment, and stays before wrapping past `L - 1`. -/
lemma pos_cSucc_att {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {base l : Fin L} (hbase : AttIdx G cyc H base) (hl : AttIdx G cyc H l) :
    pos base (cSucc l) = pos base l + 1 ∧ pos base (cSucc l) ≤ L - 1 := by
  have hL : 3 ≤ L := hmax.1.1
  by_cases hbl : l = base
  · subst l
    have h1 : pos base (cSucc base) = 1 := pos_cSucc_self hL base
    rw [h1, pos_self]
    omega
  · have hb := att_fdist_bounds hmax hconn hdisj hbase hl (Ne.symm hbl)
    have hcs_ne : cSucc l ≠ base := by
      intro heq
      have hlp : l = cPred base := by
        have h := congrArg cPred heq
        simpa [cPred_cSucc] using h
      have hatt : AttIdx G cyc H (cPred base) := by simpa [hlp] using hl
      have hbase' : AttIdx G cyc H (cSucc (cPred base)) := by
        simpa [cSucc_cPred] using hbase
      exact false_of_att_consec hmax hconn hdisj hatt hbase'
    have heq : pos base (cSucc l) = pos base l + 1 := by
      have h := pos_cSucc_of_ne (base := base) (a := l) hcs_ne
      simpa [pos] using h
    refine ⟨heq, ?_⟩
    have hposl : pos base l = fdist base l := rfl
    omega

/-- Any successor of an attachment different from `c` lies at position at least
`fdist c c' + 1` relative to `c`, provided `c'` is the next attachment after `c`. -/
lemma pos_cSucc_ge_of_att_ne {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {c c' l : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcnext : IsNextAtt G cyc H c c') (hl : AttIdx G cyc H l) (hlc : l ≠ c) :
    fdist c c' + 1 ≤ pos c (cSucc l) := by
  have hbase := pos_cSucc_att hmax hconn hdisj hcnext.att_a hl
  have hmin : fdist c c' ≤ fdist c l := hcnext.min hl hlc
  have hpl : pos c l = fdist c l := rfl
  omega

/-- If a cycle position `s` of a successor `u_k` lies between the successor
positions of `c'` and `a` relative to `c`, then `u_k` lies on the closed cycle
arc `C[u_{k+1}, u_a]`. -/
lemma good_of_pos_between {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {c c' a l : Fin L}
    (hc : AttIdx G cyc H c) (hc' : AttIdx G cyc H c') (ha : AttIdx G cyc H a)
    (hl : AttIdx G cyc H l)
    (hb1 : pos c (cSucc c') ≤ pos c (cSucc l))
    (hb2 : pos c (cSucc l) ≤ pos c (cSucc a)) :
    fdist (cSucc c') (cSucc l) ≤ fdist (cSucc c') (cSucc a) := by
  have hle1 : pos c (cSucc c') ≤ pos c (cSucc l) := hb1
  have hle2 : pos c (cSucc l) ≤ pos c (cSucc a) := hb2
  have hfd1 := fdist_eq_sub_of_pos_le c (cSucc c') (cSucc l) hle1
  have hfd2 : fdist (cSucc c') (cSucc a) =
      pos c (cSucc a) - pos c (cSucc c') :=
    fdist_eq_sub_of_pos_le c (cSucc c') (cSucc a) (le_trans hle1 hle2)
  rw [hfd1, hfd2]
  omega

/-- Forward cyclic distance is preserved by reversing the cycle with the
arguments swapped. -/
lemma fdist_revIdx {L : ℕ} (a b : Fin L) :
    fdist (revIdx a) (revIdx b) = fdist b a := by
  by_cases hab : a = b
  · subst b
    rw [fdist_eq_zero_iff.mpr rfl, fdist_eq_zero_iff.mpr rfl]
  · let s : ℕ := fdist b a
    have hs : s < L := fdist_lt b a
    have hba : (next^[s]) b = a := next_iter_fdist b a
    have hbval : (b.val + s) % L = a.val := by
      have h := congrArg Fin.val hba
      simpa [next_iter_val] using h
    have ha_lt : a.val < L := a.isLt
    have hb_lt : b.val < L := b.isLt
    have hval : ((next^[s]) (revIdx a)).val = (L - 1 - b.val) := by
      rw [next_iter_val]
      simp only [revIdx]
      have hlt_case : (b.val + s) % L = a.val := hbval
      by_cases hcase : b.val + s < L
      · rw [Nat.mod_eq_of_lt hcase] at hlt_case
        have hsum : L - 1 - a.val + s = L - 1 - b.val := by omega
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      · have hge : L ≤ b.val + s := by omega
        have hlt2L : b.val + s < 2 * L := by omega
        have hsum_eq : b.val + s = a.val + L := by
          have hmod := hlt_case
          rw [Nat.mod_eq_sub_mod (by omega)] at hmod
          rw [Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        have hsum : L - 1 - a.val + s = (L - 1 - b.val) + L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hiter : (next^[s]) (revIdx a) = revIdx b := by
      apply Fin.ext
      rw [hval]
      simp [revIdx]
    have hfdlt : fdist (revIdx a) (revIdx b) < L := fdist_lt _ _
    have hiter' : (next^[s]) (revIdx a) = (next^[fdist (revIdx a) (revIdx b)]) (revIdx a) := by
      rw [hiter, next_iter_fdist]
    have hseq : s = fdist (revIdx a) (revIdx b) := (next_iter_eq_iff hs hfdlt).mp hiter'
    simpa [s] using hseq.symm

/-- On an open cycle arc, the forward distance from a point to the far
endpoint is the total distance minus the distance from the start. -/
lemma fdist_eq_sub_of_onOpen {L : ℕ} {c c' y : Fin L} (h : OnOpen c c' y) :
    fdist y c' = fdist c c' - fdist c y := by
  have hp : pos c y ≤ pos c c' := le_of_lt (by simpa [pos] using h.2)
  have hsub := fdist_eq_sub_of_pos_le c y c' hp
  simpa [pos] using hsub

/-- Reversing the cycle sends the open arc from `c'` to `c` to the open arc
from `c` to `c'` under `revIdx`. -/
lemma onOpen_revIdx_iff {L : ℕ} {c c' y : Fin L} :
    OnOpen (revIdx c') (revIdx c) (revIdx y) ↔ OnOpen c c' y := by
  constructor
  · intro h
    unfold OnOpen at h ⊢
    rw [fdist_revIdx, fdist_revIdx] at h
    have hyc'_pos : 0 < fdist y c' := h.1
    have hyc'_lt : fdist y c' < fdist c c' := h.2
    have hyc : y ≠ c := by
      intro he
      subst y
      exact lt_irrefl _ hyc'_lt
    have hp0 : 0 < fdist c y := fdist_pos_of_ne (Ne.symm hyc)
    refine ⟨hp0, ?_⟩
    by_contra hge
    have hle : fdist c c' ≤ fdist c y := by omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hpos : pos c c' < pos c y := by simpa [pos] using hlt
      have hfd : fdist y c' = L - pos c y + pos c c' := by
        have h' := fdist_eq_wrap_of_pos_gt c y c' hpos
        simpa [pos] using h'
      have hposy_lt : pos c y < L := pos_lt c y
      have hpc' : pos c c' = fdist c c' := rfl
      have hpy : pos c y = fdist c y := rfl
      rw [hpc', hpy] at hpos hfd
      rw [hpy] at hposy_lt
      omega
    · have heq' : fdist c y = fdist c c' := heq.symm
      have hyc' : y = c' := pos_injective c (by simpa [pos] using heq')
      subst y
      rw [fdist_eq_zero_iff.mpr rfl] at hyc'_pos
      exact lt_irrefl _ hyc'_pos
  · intro h
    unfold OnOpen at h ⊢
    rw [fdist_revIdx, fdist_revIdx]
    have hsub := fdist_eq_sub_of_onOpen h
    rw [hsub]
    omega

/-- Reversing the cycle preserves attachment indices up to `revIdx`. -/
lemma attIdx_revIdx_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (i : Fin L) :
    AttIdx G (fun k => cyc (revIdx k)) H i ↔ AttIdx G cyc H (revIdx i) := by
  constructor
  · rintro ⟨x, hx, hadj⟩
    exact ⟨x, hx, hadj⟩
  · rintro ⟨x, hx, hadj⟩
    exact ⟨x, hx, hadj⟩

/-- Reversing the cycle preserves the cardinality of the attachment set. -/
lemma card_AttSet_revIdx {G : SimpleGraph V} {L : ℕ} (cyc : Fin L → V) (H : Finset V) :
    (AttSet G (fun k => cyc (revIdx k)) H).card = (AttSet G cyc H).card := by
  classical
  have himg : AttSet G (fun k => cyc (revIdx k)) H =
      (AttSet G cyc H).image revIdx := by
    ext i
    constructor
    · intro hi
      refine Finset.mem_image.mpr ⟨revIdx i, ?_, revIdx_involutive i⟩
      exact mem_AttSet.mpr ((attIdx_revIdx_iff i).mp (mem_AttSet.mp hi))
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact mem_AttSet.mpr ((attIdx_revIdx_iff (revIdx j)).mpr
        (by simpa [revIdx_involutive] using mem_AttSet.mp hj))
  rw [himg, Finset.card_image_of_injective _ revIdx_injective]

/-- Reversing the cycle reverses the cyclic order of consecutive attachments. -/
lemma isNextAtt_revIdx {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b : Fin L} (h : IsNextAtt G cyc H a b) :
    IsNextAtt G (fun k => cyc (revIdx k)) H (revIdx b) (revIdx a) := by
  refine ⟨(attIdx_revIdx_iff (revIdx b)).mpr (by simpa [revIdx_involutive] using h.att_b),
    (attIdx_revIdx_iff (revIdx a)).mpr (by simpa [revIdx_involutive] using h.att_a), ?_, ?_⟩
  · intro heq
    exact h.ne (revIdx_injective heq).symm
  · intro d hd hdb
    rw [attIdx_revIdx_iff] at hd
    let c0 : Fin L := revIdx d
    have hd_eq : d = revIdx c0 := (revIdx_involutive d).symm
    have hc0_ne_b : c0 ≠ b := by
      intro heq
      apply hdb
      rw [hd_eq, heq]
    change fdist (revIdx b) (revIdx a) ≤ fdist (revIdx b) d
    rw [fdist_revIdx, hd_eq, fdist_revIdx]
    by_cases hc0a : c0 = a
    · rw [hc0a]
    · have hd_pos : 0 < fdist a b := h.fdist_pos
      have hmin : fdist a b ≤ fdist a c0 := h.min hd hc0a
      have hpos_lt : pos a b < pos a c0 := by
        refine lt_of_le_of_ne (by simpa [pos] using hmin) ?_
        intro heq
        have hc0b : c0 = b := pos_injective a (by simpa [pos] using heq.symm)
        exact hc0_ne_b hc0b
      have hfd : fdist c0 b = L - pos a c0 + pos a b :=
        fdist_eq_wrap_of_pos_gt a c0 b hpos_lt
      have hp_lt : pos a c0 < L := pos_lt a c0
      have hposb : pos a b = fdist a b := rfl
      omega

/-! ## Component Lemma 1 in arc form -/

/-- Reversing the cycle orientation preserves the notion of a cycle vertex. -/
lemma Cmem_revCyc_iff {L : ℕ} (cyc : Fin L → V) (z : V) :
    Cmem (fun i => cyc (revIdx i)) z ↔ Cmem cyc z := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨revIdx i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨revIdx i, by simpa [revIdx_involutive] using hi⟩

/-- An arc remains an arc after reversing the orientation of the cycle. -/
def arc_reindexRev {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x y : V} (B : Arc G cyc H x y) :
    Arc G (fun i => cyc (revIdx i)) H x y where
  p := B.p
  isPath := B.isPath
  interior := by
    intro z hz hzx hzy
    have h := B.interior z hz hzx hzy
    exact ⟨fun hc => h.1 ((Cmem_revCyc_iff cyc z).mp hc), h.2⟩

/-- **Lemma 1 (U-U case, arc form):** there is no arc between the successors
of two distinct attachment vertices of one component. -/
lemma no_arc_USucc_distinct {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i j : Fin L} (hij : i ≠ j)
    (hi : AttIdx G cyc H i) (hj : AttIdx G cyc H j)
    (B : Arc G cyc H (cyc (cSucc i)) (cyc (cSucc j))) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  obtain ⟨P, z, hzS, hzi, hzj, _⟩ :=
    exists_HPath hcyc hconn hdisj hi hj hij
  have hlenP : 2 ≤ P.p.length := P.length_ge_two hzS hzi hzj
  have hui_ne_uj : cyc (cSucc i) ≠ cyc (cSucc j) := by
    intro heq
    exact hij (cSucc_injective (hcyc heq))
  have hlenB : 1 ≤ B.p.length := isPath_one_le_length_of_ne B.isPath hui_ne_uj
  -- Cyclic distance `p = fdist i j` is at least `2` and at most `L - 2`.
  let p : ℕ := fdist i j
  have hp_pos : 0 < p := fdist_pos_of_ne hij
  have hp_ge2 : 2 ≤ p := by
    by_contra hlt
    have hp1 : p = 1 := by omega
    have hnext : (next^[1]) i = j := by
      simpa [hp1, p] using next_iter_fdist i j
    have hsucc : cSucc i = j := by
      rw [cSucc_eq_next]
      simpa using hnext
    exact false_of_att_consec hmax hconn hdisj hi (by simpa [hsucc] using hj)
  have hp_le : p ≤ L - 2 := by
    have hltL : p < L := by simpa [p] using fdist_lt i j
    by_contra hgt
    have hp_eq : p = L - 1 := by omega
    have hsum : fdist i j + fdist j i = L := fdist_add_fdist_eq hij
    have hji : fdist j i = 1 := by omega
    have hnext : (next^[1]) j = i := by
      simpa [hji] using next_iter_fdist j i
    have hsucc : cSucc j = i := by
      rw [cSucc_eq_next]
      simpa using hnext
    exact false_of_att_consec hmax hconn hdisj hj (by simpa [hsucc] using hi)
  -- Position facts relative to `i`.
  have hpos_ui : pos i (cSucc i) = 1 := by simpa [pos] using pos_cSucc_self hL i
  have hpos_ij : pos i j = p := rfl
  have hcsj_ne_i : cSucc j ≠ i := by
    intro heq
    exact false_of_att_consec hmax hconn hdisj hj (by rwa [← heq] at hi)
  have hpos_uj : pos i (cSucc j) = p + 1 := by
    have h := pos_cSucc_of_ne (base := i) (a := j) hcsj_ne_i
    simpa [pos, p] using h
  have hfd_uij : fdist (cSucc i) j = p - 1 := by
    have hle : pos i (cSucc i) ≤ pos i j := by rw [hpos_ui, hpos_ij]; omega
    have h := fdist_eq_sub_of_pos_le i (cSucc i) j hle
    rw [hpos_ui, hpos_ij] at h
    omega
  have hfd_ui_uj : fdist (cSucc i) (cSucc j) = p := by
    have hle : pos i (cSucc i) ≤ pos i (cSucc j) := by rw [hpos_ui, hpos_uj]; omega
    have h := fdist_eq_sub_of_pos_le i (cSucc i) (cSucc j) hle
    rw [hpos_ui, hpos_uj] at h
    omega
  have hfd_uji : fdist (cSucc j) i = L - p - 1 := by
    have hcond : pos i i < pos i (cSucc j) := by
      rw [pos_self, hpos_uj]; omega
    have h := fdist_eq_wrap_of_pos_gt i (cSucc j) i hcond
    rw [pos_self, Nat.add_zero, hpos_uj] at h
    omega
  -- Two paths from `cyc i` to `cyc (cSucc i)`.
  let seg1 : G.Walk (cyc j) (cyc (cSucc i)) :=
    (cycSegWalk hc (cSucc i) j).reverse
  let seg2 : G.Walk (cyc (cSucc j)) (cyc i) := cycSegWalk hc (cSucc j) i
  let W1 : G.Walk (cyc i) (cyc (cSucc i)) := P.p.append seg1
  let W2 : G.Walk (cyc (cSucc i)) (cyc i) := B.p.append seg2
  have hseg1_path : seg1.IsPath := (cycSegWalk_isPath hc (cSucc i) j).reverse
  have hseg2_path : seg2.IsPath := cycSegWalk_isPath hc (cSucc j) i
  have hstart1 : cyc i ∉ seg1.support.tail := by
    rw [mem_cycSegWalk_reverse_tail_iff hc]
    rintro ⟨hle, _⟩
    have hcc : fdist (cSucc i) i = L - 1 := fdist_cSucc_self hL i
    omega
  have hstart2 : cyc (cSucc i) ∉ seg2.support.tail := by
    rw [mem_cycSegWalk_tail_pos_of_gt hc (base := i) (u := cSucc j) (v := i)]
    · rw [hpos_ui, hpos_uj, pos_self]
      omega
    · rw [pos_self, hpos_uj]
      omega
  have hseg1_C : ∀ t ∈ seg1.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_reverse_tail_mem_Cmem hc (cSucc i) j ht
  have hseg2_C : ∀ t ∈ seg2.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_tail_mem_Cmem hc (cSucc j) i ht
  have hP_seg1 : P.p.support.tail.Disjoint seg1.support.tail := by
    refine HPath.tail_disjoint_of_tail_C P hdisj hseg1_C ?_
    rw [mem_cycSegWalk_reverse_tail_iff hc]
    rintro ⟨_, hne⟩
    exact hne rfl
  have hB_seg2 : B.p.support.tail.Disjoint seg2.support.tail := by
    refine arc_tail_disjoint_of_tail_C B ⟨cSucc j, rfl⟩ hseg2_C ?_
    exact start_not_mem_tail hseg2_path
  have hP_B : P.p.support.tail.Disjoint B.p.support.tail := by
    rw [List.disjoint_left]
    intro w hwP hwB
    by_cases hwC : Cmem cyc w
    · have hwPj : w = cyc j := P.Cmem_of_mem_tail hdisj hwP hwC
      have hwBj : w = cyc (cSucc j) :=
        arc_Cmem_of_mem_tail B ⟨cSucc j, rfl⟩ hwB hwC
      have heq : cyc j = cyc (cSucc j) := hwPj.symm.trans hwBj
      exact cSucc_ne_self hL j (hcyc heq).symm
    · have hwH : w ∈ H := P.mem_H_of_mem_tail hwP hwC
      exact (arc_not_mem_H_of_mem_tail B ⟨cSucc j, rfl⟩ hwB hwC) hwH
  have hP_seg2 : P.p.support.tail.Disjoint seg2.support.tail := by
    refine HPath.tail_disjoint_of_tail_C P hdisj hseg2_C ?_
    rw [mem_cycSegWalk_tail_iff hc]
    rintro ⟨hle, _⟩
    have hcc : fdist (cSucc j) j = L - 1 := fdist_cSucc_self hL j
    omega
  have hseg1_B : seg1.support.tail.Disjoint B.p.support.tail := by
    have hnot : cyc (cSucc j) ∉ seg1.support.tail := by
      rw [mem_cycSegWalk_reverse_tail_iff hc]
      rintro ⟨hle, _⟩
      rw [hfd_ui_uj, hfd_uij] at hle
      omega
    exact (arc_tail_disjoint_of_tail_C B ⟨cSucc j, rfl⟩ hseg1_C hnot).symm
  have hseg1_seg2 : seg1.support.tail.Disjoint seg2.support.tail := by
    rw [List.disjoint_left]
    intro w hw1 hw2
    have hwC := hseg1_C w hw1
    obtain ⟨t, rfl⟩ := hwC
    have h1 := (mem_cycSegWalk_reverse_tail_pos_of_le hc (base := i)
      (u := cSucc i) (v := j) (by rw [hpos_ui, hpos_ij]; omega)).mp hw1
    have h2 := (mem_cycSegWalk_tail_pos_of_gt hc (base := i)
      (u := cSucc j) (v := i) (by rw [hpos_uj, pos_self]; omega)).mp hw2
    rw [hpos_ui] at h1
    rw [hpos_uj, pos_self] at h2
    omega
  have hW1_path : W1.IsPath :=
    isPath_append_of_tail_disjoint P.isPath hseg1_path hstart1 hP_seg1
  have hW2_path : W2.IsPath :=
    isPath_append_of_tail_disjoint B.isPath hseg2_path hstart2 hB_seg2
  have hWdisj : W1.support.tail.Disjoint W2.support.tail := by
    rw [List.disjoint_left]
    intro w hw1 hw2
    have hw1' := hw1
    have hw2' := hw2
    dsimp only [W1] at hw1'
    dsimp only [W2] at hw2'
    rw [support_tail_append_walk] at hw1' hw2'
    simp only [List.mem_append] at hw1' hw2'
    rcases hw1' with hP | hS1
    · rcases hw2' with hB | hS2
      · exact List.disjoint_left.mp hP_B hP hB
      · exact List.disjoint_left.mp hP_seg2 hP hS2
    · rcases hw2' with hB | hS2
      · exact List.disjoint_left.mp hseg1_B hS1 hB
      · exact List.disjoint_left.mp hseg1_seg2 hS1 hS2
  have hW1_len : W1.length = P.p.length + (p - 1) := by
    dsimp only [W1, seg1]
    rw [Walk.length_append, Walk.length_reverse, cycSegWalk_length, hfd_uij]
  have hW2_len : W2.length = B.p.length + (L - p - 1) := by
    dsimp only [W2, seg2]
    rw [Walk.length_append, cycSegWalk_length, hfd_uji]
  have hW1_gt : 1 < W1.length := by omega
  have hW2_gt : 1 < W2.length := by omega
  have hlong : L < W1.length + W2.length := by omega
  exact false_of_two_paths' hmax hW1_path hW2_path hWdisj hW1_gt hW2_gt hlong

/-- **Lemma 1 (W-W case, arc form):** there is no arc between the predecessors
of two distinct attachment vertices of one component. -/
lemma no_arc_WPred_distinct {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i j : Fin L} (hij : i ≠ j)
    (hi : AttIdx G cyc H i) (hj : AttIdx G cyc H j)
    (B : Arc G cyc H (cyc (cPred i)) (cyc (cPred j))) : False := by
  classical
  let cycR : Fin L → V := fun k => cyc (revIdx k)
  have hmaxR : IsLongestCycle G L cycR := by
    refine ⟨?_, hmax.2⟩
    obtain ⟨hL, hinj, hadj⟩ := hmax.1
    refine ⟨hL, hinj.comp revIdx_injective, fun k => ?_⟩
    dsimp only [cycR]
    rw [revIdx_cSucc]
    simpa [cSucc_cPred] using (hadj (cPred (revIdx k))).symm
  have hdisjR : ∀ x ∈ H, ∀ k : Fin L, x ≠ cycR k := by
    intro x hx k hkx
    exact hdisj x hx (revIdx k) hkx
  have hiR : AttIdx G cycR H (revIdx i) := by
    obtain ⟨x, hxH, hxi⟩ := hi
    refine ⟨x, hxH, ?_⟩
    dsimp only [cycR]
    simpa [revIdx_involutive] using hxi
  have hjR : AttIdx G cycR H (revIdx j) := by
    obtain ⟨x, hxH, hxj⟩ := hj
    refine ⟨x, hxH, ?_⟩
    dsimp only [cycR]
    simpa [revIdx_involutive] using hxj
  have hijR : revIdx i ≠ revIdx j := fun h => hij (revIdx_injective h)
  have hR_succ_i : cycR (cSucc (revIdx i)) = cyc (cPred i) := by
    dsimp only [cycR]
    rw [revIdx_cSucc, revIdx_involutive]
  have hR_succ_j : cycR (cSucc (revIdx j)) = cyc (cPred j) := by
    dsimp only [cycR]
    rw [revIdx_cSucc, revIdx_involutive]
  let BR : Arc G cycR H (cycR (cSucc (revIdx i))) (cycR (cSucc (revIdx j))) := by
    rw [hR_succ_i, hR_succ_j]
    exact arc_reindexRev B
  exact no_arc_USucc_distinct hmaxR hconn hdisjR hijR hiR hjR BR

/-! ## Position helpers for the main Lemma 6 argument -/

/-- If `a` and `b` are consecutive attachments, the successor of `b` is one
position after `a`, and in particular is not `a`. -/
lemma pos_cSucc_next_att {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b) :
    pos a (cSucc b) = pos a b + 1 := by
  have hne : cSucc b ≠ a := by
    intro hEq
    exact false_of_att_consec hmax hconn hdisj hnext.att_b
      (by simpa [hEq] using hnext.att_a)
  exact pos_cSucc_of_ne hne

/-- The successor of the second endpoint of an open segment lies at position
`fdist c c' + 1` relative to the first endpoint. -/
lemma pos_cSucc_c'_of_next {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {c c' : Fin L} (hnext : IsNextAtt G cyc H c c') :
    pos c (cSucc c') = pos c c' + 1 :=
  pos_cSucc_next_att hmax hconn hdisj hnext

/-- A strict interior vertex has position at most the segment length minus two. -/
lemma pos_inner_le_sub_two {L : ℕ} {a b y : Fin L} (hy : InInner a b y) :
    pos a y ≤ pos a b - 2 := by
  have h := hy.2.2
  change fdist a y + 2 ≤ fdist a b at h
  change fdist a y ≤ fdist a b - 2
  omega

/-- For a strict interior vertex, its successor is still an open-segment vertex. -/
lemma onOpen_cSucc_of_inner {L : ℕ} {a b y : Fin L} (hy : InInner a b y) :
    OnOpen a b (cSucc y) := by
  have hd := hy.1
  have hy2 := hy.2.1
  have hyd := hy.2.2
  have hdlt : fdist a b < L := fdist_lt a b
  have hL : 3 ≤ L := by omega
  have hlt : pos a y + 1 < L := by
    change fdist a y + 1 < L
    omega
  have hpos : pos a (cSucc y) = pos a y + 1 := by
    simpa [pos] using pos_cSucc_of_lt hL hlt
  unfold OnOpen
  change 0 < fdist a (cSucc y) ∧ fdist a (cSucc y) < fdist a b
  change fdist a (cSucc y) = fdist a y + 1 at hpos
  rw [hpos]
  omega

/-- A cycle vertex lying strictly inside a segment is not a successor of an
attachment other than the segment's first attachment. -/
lemma not_USucc_of_inner_ne_u {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {c c' y : Fin L} (hnext : IsNextAtt G cyc H c c') (hy : InInner c c' y) :
    cyc y ∉ USucc G cyc H := by
  intro hmem
  have hcyc := hmax.1.2.1
  have hEq := (mem_USucc_iff_of_InSeg hcyc hmax hconn hdisj hnext hy.onOpen).mp hmem
  have hpos : fdist c y = 1 := by
    rw [hEq]
    simpa [pos] using pos_cSucc_self hmax.1.1 c
  have h2 := hy.2.1
  omega

/-- A cycle vertex strictly inside a segment is not the successor of the
attachment starting the segment. -/
lemma ne_u_of_inner {L : ℕ} {c c' y : Fin L} (hy : InInner c c' y) :
    cSucc y ≠ c := by
  have hypos : 0 < fdist c y := by
    have := hy.2.1
    omega
  intro hEq
  have hpred : y = cPred c := by
    have hc := congrArg cPred hEq
    simpa [cPred_cSucc] using hc
  have hpos_pred : fdist c (cPred c) = L - 1 := by
    exact pos_eq_pred_of_cSucc_eq_base (by
      have hd := hy.1
      have hdlt := fdist_lt c c'
      omega) (cSucc_cPred c)
  have hpos_y : fdist c y = L - 1 := by rw [hpred]; exact hpos_pred
  have hlt := fdist_lt c c'
  have h3 := hy.2.2
  omega

/-- The predecessor of the second endpoint of a segment is strictly before the
successor of the second endpoint. -/
lemma pos_cPred_lt_cSucc {L : ℕ} {c c' : Fin L} (hcc' : c ≠ c')
    (hsucc_ne : cSucc c' ≠ c) :
    pos c (cPred c') < pos c (cSucc c') := by
  have hd_pos : 0 < fdist c c' := fdist_pos_of_ne hcc'
  have hpred : pos c (cPred c') = pos c c' - 1 :=
    pos_cPred_of_ne hcc'
  have hsucc : pos c (cSucc c') = pos c c' + 1 :=
    pos_cSucc_of_ne hsucc_ne
  omega

/-- A target `c` is within distance `d` from `a` if `c` is within distance `d`
from `b` and the forward distance from `a` to `b` exceeds `d`. \(\square\) -/
lemma fdist_le_of_fdist_right_le {L : ℕ} (a b c : Fin L)
    (h : fdist b c ≤ fdist a c) : fdist a b ≤ fdist a c := by
  by_cases hx : fdist a b ≤ fdist a c
  · exact hx
  · exfalso
    have hgt : fdist a c < fdist a b := lt_of_not_ge hx
    have hbc : fdist b c = L - pos a b + pos a c := by
      have hpos : pos a c < pos a b := by simpa [pos] using hgt
      have h' := fdist_eq_wrap_of_pos_gt a b c hpos
      simpa [pos] using h'
    have hlt : pos a b < L := pos_lt a b
    have hpc : pos a c = fdist a c := rfl
    have hpb : pos a b = fdist a b := rfl
    rw [hbc, hpc] at h
    rw [hpb] at hlt
    omega

/-- On a strict interior vertex, the successor's position increases by one. -/
lemma pos_cSucc_of_inner {L : ℕ} {c c' y : Fin L} (hy : InInner c c' y) :
    pos c (cSucc y) = pos c y + 1 := by
  have hy2 := hy.2.1
  have hyd := hy.2.2
  have hdlt := fdist_lt c c'
  have hL : 3 ≤ L := by
    have hd := hy.1
    omega
  have hlt : pos c y + 1 < L := by
    change fdist c y + 1 < L
    omega
  exact pos_cSucc_of_lt hL hlt

/-- A strict interior vertex cannot equal the target predecessor endpoint. -/
lemma inner_ne_wPred {L : ℕ} {c c' y : Fin L} (hy : InInner c c' y) :
    y ≠ cPred c' := by
  have hypos := hy.2.1
  have hyd := hy.2.2
  intro hEq
  subst y
  have hpred : pos c (cPred c') = pos c c' - 1 := by
    have hne : c ≠ c' := by
      intro h
      subst c'
      have hd := hy.1
      rw [fdist_eq_zero_iff.mpr rfl] at hd
      omega
    exact pos_cPred_of_ne hne
  have hypos' : 2 ≤ pos c (cPred c') := by simpa [pos] using hypos
  have hyd' : pos c (cPred c') + 2 ≤ pos c c' := by
    simpa [pos] using hyd
  rw [hpred] at hypos' hyd'
  omega

/-- A vertex in an open segment that is not the predecessor of the endpoint
has successor still strictly inside that segment (or is itself the predecessor). -/
lemma fdist_cSucc_le_of_onOpen {L : ℕ} {c c' y : Fin L} (hy : InInner c c' y) :
    fdist c (cSucc y) ≤ fdist c c' - 1 := by
  have hpos := pos_cSucc_of_inner hy
  have hyd := hy.2.2
  change fdist c (cSucc y) = fdist c y + 1 at hpos
  omega

/-- Base case of the target-arc construction: if the arc endpoint is already
`w_{c'} = cyc (cPred c')`, reversing the arc gives the required arc from
`w_{c'}` to `u_l`. -/
lemma target_arc_of_endpoint {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b c c' l y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c')
    (hl : AttIdx G cyc H l)
    (hyw : y = cPred c')
    (B : Arc G cyc H (cyc (cSucc l)) (cyc y))
    (hlow : pos c (cSucc c') ≤ pos c (cSucc l))
    (hhi : pos c (cSucc l) ≤ pos c (cSucc a)) :
    ∃ l' : Fin L, AttIdx G cyc H l' ∧
      fdist (cSucc c') (cSucc l') ≤ fdist (cSucc c') (cSucc a) ∧
      Nonempty (Arc G cyc H (cyc (cPred c')) (cyc (cSucc l'))) := by
  refine ⟨l, hl, ?_, ?_⟩
  · exact good_of_pos_between hmax hconn hdisj hcnext.att_a hcnext.att_b
      hnext.att_a hl hlow hhi
  · rw [hyw] at B
    exact ⟨B.symm⟩

/-- **Iterated target-arc construction (Lemma 6, second assertion).** Starting
from an arc from `u_l` to `y` inside the segment `c, c'`, with `u_l` on the
closed cycle arc `C[u_{c'}, u_a]`, one obtains an arc from `w_{c'} = cyc
(cPred c')` to some `u_{l'}` lying on the same closed arc. -/
lemma exists_target_arc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b c c' : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c')
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1)) :
    ∀ (n : ℕ) (l y : Fin L), AttIdx G cyc H l → OnOpen c c' y →
      Arc G cyc H (cyc (cSucc l)) (cyc y) →
      pos c (cSucc c') ≤ pos c (cSucc l) →
      pos c (cSucc l) ≤ pos c (cSucc a) →
      n = pos c (cPred c') - pos c y →
      ∃ l' : Fin L, AttIdx G cyc H l' ∧
        fdist (cSucc c') (cSucc l') ≤ fdist (cSucc c') (cSucc a) ∧
        Nonempty (Arc G cyc H (cyc (cPred c')) (cyc (cSucc l'))) := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd2 : 2 ≤ fdist c c' := hcnext.fdist_ge_two hmax hconn hdisj
  have hsucc_c'_pos : pos c (cSucc c') = pos c c' + 1 :=
    pos_cSucc_c'_of_next hmax hconn hdisj hcnext
  have hDpos : pos c (cPred c') = pos c c' - 1 := by
    simpa [pos] using pos_cPred_of_ne (base := c) (a := c') hcnext.ne
  intro n
  induction n with
  | zero =>
      intro l y hl hy B hlow hhi hn
      have hpy_lt : pos c y < pos c c' := by simpa [pos] using hy.2
      have hyw : y = cPred c' := by
        have hEqpos : pos c y = pos c (cPred c') := by omega
        exact pos_injective c hEqpos
      exact target_arc_of_endpoint hmax hconn hdisj hnext hcnext hl hyw B hlow hhi
  | succ n ih =>
      intro l y hl hy B hlow hhi hn
      have hpy_lt : pos c y < pos c c' := by simpa [pos] using hy.2
      have hyw : y ≠ cPred c' := by
        intro hEq
        have hpos_eq : pos c y = pos c (cPred c') := by rw [hEq]
        omega
      have hyu : y ≠ cSucc c := by
        intro hEq
        have hlne_c : l ≠ c := by
          intro hlc
          subst l
          have hpos1 : pos c (cSucc c) = 1 := pos_cSucc_self hL c
          rw [hpos1] at hlow
          omega
        have B' : Arc G cyc H (cyc (cSucc l)) (cyc (cSucc c)) := by
          simpa [hEq] using B
        exact no_arc_USucc_distinct hmax hconn hdisj hlne_c hl hcnext.att_a B'
      have hyinner : InInner c c' y :=
        inInner_of_onOpen_ne_endpoints hmax hconn hdisj hcnext hy hyu hyw
      obtain ⟨j, hj, hadj⟩ :=
        exists_USucc_adj_of_inner_other hmax hconn hdisj hcnext hyinner halpha
      let E : Arc G cyc H (cyc (cSucc j)) (cyc (cSucc y)) := Arc.of_adj hadj
      have hyplus_open : OnOpen c c' (cSucc y) := onOpen_cSucc_of_inner hyinner
      have hyplus_pos : pos c (cSucc y) = pos c y + 1 := pos_cSucc_of_inner hyinner
      have hpy_lt_D : pos c y < pos c (cPred c') := by
        have hdiff : 0 < pos c (cPred c') - pos c y := by omega
        omega
      have heq_new : n = pos c (cPred c') - pos c (cSucc y) := by
        rw [hyplus_pos]
        omega
      by_cases hjl : j = l
      · subst j
        exact ih l (cSucc y) hl hyplus_open E hlow hhi heq_new
      · have hpyup : pos c y + 2 ≤ pos c c' := by
          simpa [pos] using hyinner.2.2
        have hpy2 : 2 ≤ pos c y := by
          simpa [pos] using hyinner.2.1
        have hul_ne_y : cSucc l ≠ y := by
          intro hEq
          have hpos_eq : pos c (cSucc l) = pos c y := congrArg (pos c) hEq
          omega
        have hul_ne_yplus : cSucc l ≠ cSucc y := by
          intro hEq
          have hpos_eq : pos c (cSucc l) = pos c (cSucc y) := congrArg (pos c) hEq
          omega
        have huj_ne_y : cSucc j ≠ y := by
          intro hEq
          apply not_USucc_of_inner_ne_u hmax hconn hdisj hcnext hyinner
          exact mem_USucc.mpr ⟨j, hj, by rw [hEq]⟩
        have huj_ne_yplus : cSucc j ≠ cSucc y := by
          intro hEq
          have hjy : j = y := cSucc_injective (hcyc (by simpa using congrArg cyc hEq))
          exact hcnext.not_att_of_onOpen hy (by simpa [hjy] using hj)
        have hcs_ne : cSucc l ≠ cSucc j := by
          intro hEq
          exact hjl (cSucc_injective hEq).symm
        have hUU : OnOpen (cSucc y) (cSucc l) (cSucc j) :=
          lemma2_UU hmax hconn hdisj (i1 := y) (i2 := cSucc y)
            (j1 := cSucc l) (j2 := cSucc j) rfl
            ⟨l, hl, rfl⟩ ⟨j, hj, rfl⟩
            hul_ne_y hul_ne_yplus huj_ne_y huj_ne_yplus hcs_ne
            B.symm E.symm
        have hpos_y_lt_l : pos c (cSucc y) < pos c (cSucc l) := by
          change pos c (cSucc y) = pos c y + 1 at hyplus_pos
          omega
        have hpos_l_lt_L : pos c (cSucc l) < L := pos_lt c (cSucc l)
        have hbetween :=
          pos_between_of_onOpen_pos_lt (base := c) (s := cSucc y)
            (t := cSucc l) (v := cSucc j) hpos_y_lt_l hpos_l_lt_L hUU
        have hj_ne_c : j ≠ c := by
          intro hjc
          have hgt := hbetween.1
          rw [hjc, pos_cSucc_self hL c] at hgt
          omega
        have hj_low : fdist c c' + 1 ≤ pos c (cSucc j) :=
          pos_cSucc_ge_of_att_ne hmax hconn hdisj hcnext hj hj_ne_c
        have hlow_j : pos c (cSucc c') ≤ pos c (cSucc j) := by
          have hj_low' : pos c c' + 1 ≤ pos c (cSucc j) := by
            simpa [pos] using hj_low
          omega
        have hhi_j : pos c (cSucc j) ≤ pos c (cSucc a) :=
          le_trans (le_of_lt hbetween.2) hhi
        exact ih j (cSucc y) hj hyplus_open E hlow_j hhi_j heq_new

/-- The case `j = a` in the equality contradiction for Lemma 6: an arc from
`u_a` to a strict interior vertex `y` of a later segment, together with the edge
`u_a ~ y⁺`, yields a cycle longer than `cyc` when `u_a = w_b`. -/
lemma false_of_inner_adj_ua {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b c c' y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (hy : InInner c c' y)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (hadj : G.Adj (cyc (cSucc a)) (cyc (cSucc y)))
    (hEq : cyc (cSucc a) = cyc (cPred b)) : False := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hpos_u1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hpos_w1 : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hindex : cSucc a = cPred b := hcyc hEq
  have hpos_ab : pos a b = 2 := by
    have hp := congrArg (pos a) hindex
    rw [hpos_u1, hpos_w1] at hp
    omega
  have hb_le_c : pos a b ≤ pos a c := by
    have h := hnext.min hcnext.att_a hca
    simpa [pos] using h
  obtain ⟨hpc_lt_py, hpc2_py, hpy_ltL⟩ :=
    pos_inner_other hmax hconn hdisj hnext.att_a hcnext hca hy
  have hpos_yplus : pos a (cSucc y) = pos a y + 1 :=
    pos_cSucc_of_lt hL hpy_ltL
  have hb_lt_y : pos a b < pos a y := by omega
  have hby_le : pos a b ≤ pos a y := le_of_lt hb_lt_y
  obtain ⟨HP, zH, hzHP, hza, hzb, hzHmem⟩ :=
    exists_HPath hcyc hconn hdisj hnext.att_a hnext.att_b hnext.ne
  have hHP_len : 2 ≤ HP.p.length := HPath.length_ge_two HP hzHP hza hzb
  let s : V := cyc (cSucc a)
  let t : V := cyc a
  let E : G.Walk s (cyc (cSucc y)) := hadj.toWalk
  let W7 : G.Walk (cyc (cSucc y)) t := cycSegWalk hc (cSucc y) a
  let HPp : G.Walk t (cyc b) := HP.p
  let Seg : G.Walk (cyc b) (cyc y) := cycSegWalk hc b y
  let Brev : G.Walk (cyc y) s := B.p.reverse
  let Pwalk : G.Walk s t := E.append W7
  let Q1 : G.Walk t (cyc y) := HPp.append Seg
  let Qwalk : G.Walk t s := Q1.append Brev
  have hW7_Cmem : ∀ z ∈ W7.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc (cSucc y) a hz
  have hSeg_Cmem : ∀ z ∈ Seg.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc b y hz
  have hW7_mem : ∀ k : Fin L,
      cyc k ∈ W7.support.tail ↔
        pos a (cSucc y) < pos a k ∨ pos a k = 0 := by
    intro k
    dsimp [W7]
    have hwrap : pos a a < pos a (cSucc y) := by
      rw [pos_self, hpos_yplus]
      omega
    rw [mem_cycSegWalk_tail_pos_of_gt hc (base := a) (u := cSucc y) (v := a) hwrap,
      pos_self]
    constructor
    · rintro (hk | hk)
      · exact Or.inl hk
      · exact Or.inr (by omega)
    · rintro (hk | hk)
      · exact Or.inl hk
      · exact Or.inr (by omega)
  have hSeg_mem : ∀ k : Fin L,
      cyc k ∈ Seg.support.tail ↔
        pos a b < pos a k ∧ pos a k ≤ pos a y := by
    intro k
    dsimp [Seg]
    rw [mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := b) (v := y) hby_le]
  have hE_sup : E.support = [s, cyc (cSucc y)] := by
    dsimp [E]
  have hE_tail : E.support.tail = [cyc (cSucc y)] := by
    rw [hE_sup]
    rfl
  have hE_Cmem : ∀ z ∈ E.support.tail, Cmem cyc z := by
    intro z hz
    rw [hE_tail, List.mem_singleton] at hz
    exact ⟨cSucc y, hz.symm⟩
  have hEpath : E.IsPath := hadj.isPath_toWalk
  have hW7path : W7.IsPath := cycSegWalk_isPath hc (cSucc y) a
  have hu1_not_W7 : cyc (cSucc a) ∉ W7.support.tail := by
    rw [hW7_mem (cSucc a), hpos_u1]
    omega
  have hEW : E.support.tail.Disjoint W7.support.tail := by
    rw [List.disjoint_left]
    intro z hzE hzW
    rw [hE_tail, List.mem_singleton] at hzE
    subst hzE
    rw [hW7_mem (cSucc y)] at hzW
    omega
  have hPpath : Pwalk.IsPath :=
    isPath_append_of_tail_disjoint hEpath hW7path hu1_not_W7 hEW
  have hSegpath : Seg.IsPath := cycSegWalk_isPath hc b y
  have ha_not_Seg : cyc a ∉ Seg.support.tail := by
    rw [hSeg_mem a, pos_self]
    omega
  have hb_not_Seg : cyc b ∉ Seg.support.tail := by
    rw [hSeg_mem b]
    omega
  have hHP_Seg : HP.p.support.tail.Disjoint Seg.support.tail :=
    HPath.tail_disjoint_of_tail_C HP hdisj hSeg_Cmem hb_not_Seg
  have hQ1path : Q1.IsPath :=
    isPath_append_of_tail_disjoint HP.isPath hSegpath ha_not_Seg hHP_Seg
  have hBrevpath : Brev.IsPath := B.isPath.reverse
  have hxC : Cmem cyc s := ⟨cSucc a, rfl⟩
  have ha_not_Brev : cyc a ∉ Brev.support.tail := by
    intro hz
    have hEq' := arc_reverse_Cmem_of_mem_tail B hxC hz ⟨a, rfl⟩
    have hai : a = cSucc a := hcyc hEq'
    exact cSucc_ne_self hL a hai.symm
  have hHP_Brev : HP.p.support.tail.Disjoint Brev.support.tail := by
    have hxb : s ≠ cyc b := by
      intro heq
      have hib : cSucc a = b := hcyc heq
      have hp := congrArg (pos a) hib
      rw [hpos_u1, hpos_ab] at hp
      omega
    exact (arc_reverse_tail_disjoint_HPath_tail B HP hdisj hxC hxb).symm
  have hSeg_Brev : Seg.support.tail.Disjoint Brev.support.tail := by
    have hx_not_Seg : s ∉ Seg.support.tail := by
      have hEqs : s = cyc (cSucc a) := rfl
      rw [hEqs, hSeg_mem (cSucc a), hpos_u1]
      omega
    exact (arc_reverse_tail_disjoint_of_tail_C B hxC hSeg_Cmem hx_not_Seg).symm
  have hQ1_Brev : Q1.support.tail.Disjoint Brev.support.tail := by
    dsimp [Q1]
    rw [support_tail_append_walk HPp Seg, List.disjoint_append_left]
    exact ⟨hHP_Brev, hSeg_Brev⟩
  have hQpath : Qwalk.IsPath :=
    isPath_append_of_tail_disjoint hQ1path hBrevpath ha_not_Brev hQ1_Brev
  -- Cross-tail disjointness between the two paths.
  have hb_not_E : cyc b ∉ E.support.tail := by
    rw [hE_tail, List.mem_singleton]
    intro heq
    have hib : b = cSucc y := hcyc heq
    have hp := congrArg (pos a) hib
    rw [hpos_ab, hpos_yplus] at hp
    omega
  have hE_HP : E.support.tail.Disjoint HP.p.support.tail :=
    (HPath.tail_disjoint_of_tail_C HP hdisj hE_Cmem hb_not_E).symm
  have hE_Seg : E.support.tail.Disjoint Seg.support.tail := by
    rw [List.disjoint_left]
    intro z hzE hzS
    rw [hE_tail, List.mem_singleton] at hzE
    subst hzE
    rw [hSeg_mem (cSucc y), hpos_yplus] at hzS
    omega
  have hx_not_E : s ∉ E.support.tail := by
    rw [hE_tail, List.mem_singleton]
    intro heq
    have hai : cSucc a = cSucc y := hcyc heq
    have hpos_eq := congrArg (pos a) hai
    rw [hpos_u1, hpos_yplus] at hpos_eq
    omega
  have hE_Brev : E.support.tail.Disjoint Brev.support.tail :=
    (arc_reverse_tail_disjoint_of_tail_C B hxC hE_Cmem hx_not_E).symm
  have hb_not_W7 : cyc b ∉ W7.support.tail := by
    rw [hW7_mem b, hpos_ab, hpos_yplus]
    omega
  have hW_HP : W7.support.tail.Disjoint HP.p.support.tail :=
    (HPath.tail_disjoint_of_tail_C HP hdisj hW7_Cmem hb_not_W7).symm
  have hW_Seg : W7.support.tail.Disjoint Seg.support.tail := by
    rw [List.disjoint_left]
    intro z hzW hzS
    obtain ⟨k, rfl⟩ := hW7_Cmem z hzW
    rw [hW7_mem k] at hzW
    rw [hSeg_mem k] at hzS
    omega
  have hW_Brev : W7.support.tail.Disjoint Brev.support.tail :=
    (arc_reverse_tail_disjoint_of_tail_C B hxC hW7_Cmem hu1_not_W7).symm
  have hP_tail : Pwalk.support.tail = E.support.tail ++ W7.support.tail :=
    support_tail_append_walk E W7
  have hQ_tail : Qwalk.support.tail = Q1.support.tail ++ Brev.support.tail :=
    support_tail_append_walk Q1 Brev
  have hQ1_tail : Q1.support.tail = HP.p.support.tail ++ Seg.support.tail := by
    dsimp [Q1]
    exact support_tail_append_walk HPp Seg
  have hPQ : Pwalk.support.tail.Disjoint Qwalk.support.tail := by
    rw [hP_tail, hQ_tail, hQ1_tail]
    rw [List.disjoint_append_left]
    constructor
    · rw [List.disjoint_append_right]
      constructor
      · rw [List.disjoint_append_right]
        exact ⟨hE_HP, hE_Seg⟩
      · exact hE_Brev
    · rw [List.disjoint_append_right]
      constructor
      · rw [List.disjoint_append_right]
        exact ⟨hW_HP, hW_Seg⟩
      · exact hW_Brev
  -- Length computations.
  have hE_len : E.length = 1 := by
    dsimp [E]
  have hW7_len : W7.length = L - pos a (cSucc y) := by
    dsimp [W7]
    have hwrap : pos a a < pos a (cSucc y) := by
      rw [pos_self, hpos_yplus]
      omega
    rw [cycSegWalk_length_eq_pos_wrap hc (base := a) (u := cSucc y) (v := a) hwrap,
      pos_self]
    omega
  have hSeg_len : Seg.length = pos a y - pos a b := by
    dsimp [Seg]
    rw [cycSegWalk_length_eq_pos_sub hc (base := a) (u := b) (v := y) hby_le]
  have hBrev_len : Brev.length = B.p.length := by
    dsimp [Brev]
    rw [Walk.length_reverse]
  have hPwalk_len : Pwalk.length = E.length + W7.length := by
    dsimp [Pwalk]
    rw [Walk.length_append]
  have hQ1_len : Q1.length = HP.p.length + Seg.length := by
    dsimp [Q1, HPp]
    rw [Walk.length_append]
  have hQwalk_len : Qwalk.length = Q1.length + Brev.length := by
    dsimp [Qwalk]
    rw [Walk.length_append]
  have hPlong : 1 < Pwalk.length := by
    rw [hPwalk_len, hE_len, hW7_len]
    have hylt : pos a (cSucc y) < L := pos_lt a (cSucc y)
    omega
  have hQlong : 1 < Qwalk.length := by
    rw [hQwalk_len, hQ1_len, hBrev_len]
    omega
  have hB_len : 1 ≤ B.p.length := by
    have hne : cyc (cSucc a) ≠ cyc y := by
      intro heq
      have hia : cSucc a = y := hcyc heq
      have hp := congrArg (pos a) hia
      rw [hpos_u1] at hp
      omega
    exact isPath_one_le_length_of_ne B.isPath hne
  have hlen : L < Pwalk.length + Qwalk.length := by
    rw [hPwalk_len, hQwalk_len, hQ1_len, hE_len, hW7_len, hSeg_len, hBrev_len,
      hpos_ab, hpos_yplus]
    omega
  exact false_of_two_paths' (p := Pwalk) (q := Qwalk) hmax hPpath hQpath hPQ
    hPlong hQlong hlen

/-- Lemma 6 cannot hold with `u_a = w_b`: an arc from `u_a` to any vertex `y`
of the open segment `c,c'` leads to a contradiction. -/
lemma false_of_u_a_eq_w_b {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b c c' y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy : OnOpen c c' y)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (hEq : cyc (cSucc a) = cyc (cPred b)) : False := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hindex : cSucc a = cPred b := hcyc hEq
  have hyw : y ≠ cPred c' := by
    intro hEqy
    subst y
    have hbc : b ≠ c' := by
      exact (IsNextAtt.end_ne_of_next hnext hcnext hca).symm
    have B' : Arc G cyc H (cyc (cPred b)) (cyc (cPred c')) := by
      rw [← hEq]
      exact B
    exact no_arc_WPred_distinct hmax hconn hdisj hbc hnext.att_b hcnext.att_b B'
  have hyu : y ≠ cSucc c := by
    intro hEqy
    subst y
    have hac : a ≠ c := Ne.symm hca
    have B' : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc c)) := B
    exact no_arc_USucc_distinct hmax hconn hdisj hac hnext.att_a hcnext.att_a B'
  have hyinner : InInner c c' y :=
    inInner_of_onOpen_ne_endpoints hmax hconn hdisj hcnext hy hyu hyw
  obtain ⟨j, hj, hadj⟩ :=
    exists_USucc_adj_of_inner_other hmax hconn hdisj hcnext hyinner halpha
  by_cases hja : j = a
  · subst j
    exact false_of_inner_adj_ua hmax hconn hdisj hnext hcnext hca hyinner B hadj hEq
  · let E : Arc G cyc H (cyc (cSucc j)) (cyc (cSucc y)) := Arc.of_adj hadj
    have hpyup : pos c y + 2 ≤ pos c c' := by
      simpa [pos] using hyinner.2.2
    have hpy2 : 2 ≤ pos c y := by
      simpa [pos] using hyinner.2.1
    have hyplus_pos : pos c (cSucc y) = pos c y + 1 := pos_cSucc_of_inner hyinner
    have hA_low : pos c c' + 1 ≤ pos c (cSucc a) := by
      have h := pos_cSucc_ge_of_att_ne hmax hconn hdisj hcnext hnext.att_a (Ne.symm hca)
      simpa [pos] using h
    have hA_ne_y : cSucc a ≠ y := by
      intro heq
      have hp := congrArg (pos c) heq
      omega
    have hA_ne_yplus : cSucc a ≠ cSucc y := by
      intro heq
      have hp := congrArg (pos c) heq
      omega
    have huj_ne_y : cSucc j ≠ y := by
      intro heq
      apply not_USucc_of_inner_ne_u hmax hconn hdisj hcnext hyinner
      exact mem_USucc.mpr ⟨j, hj, by rw [heq]⟩
    have huj_ne_yplus : cSucc j ≠ cSucc y := by
      intro heq
      have hjy : j = y := cSucc_injective heq
      exact hcnext.not_att_of_onOpen hy (by simpa [hjy] using hj)
    have hA_ne_uj : cSucc a ≠ cSucc j := by
      intro heq
      exact hja (cSucc_injective heq).symm
    have hUU : OnOpen (cSucc y) (cSucc a) (cSucc j) :=
      lemma2_UU hmax hconn hdisj (i1 := y) (i2 := cSucc y)
        (j1 := cSucc a) (j2 := cSucc j) rfl
        ⟨a, hnext.att_a, rfl⟩ ⟨j, hj, rfl⟩
        hA_ne_y hA_ne_yplus huj_ne_y huj_ne_yplus hA_ne_uj
        B.symm E.symm
    have hW_A : WEnd G cyc H (cSucc a) := ⟨b, hnext.att_b, hindex⟩
    have hWU : OnOpen (cSucc a) y (cSucc j) :=
      lemma2_WU hmax hconn hdisj (i1 := y) (i2 := cSucc y)
        (j1 := cSucc a) (j2 := cSucc j) rfl
        hW_A ⟨j, hj, rfl⟩
        hA_ne_y hA_ne_yplus huj_ne_y huj_ne_yplus hA_ne_uj
        B.symm E.symm
    let A : Fin L := cSucc a
    have h1lt : pos A (cSucc y) < pos A (cSucc j) := pos_gt_of_onOpen_right hUU
    have h2lt : pos A (cSucc j) < pos A y := by
      have h := hWU.2
      change fdist A (cSucc j) < fdist A y at h
      exact h
    have hsucc_pos : pos A (cSucc y) = pos A y + 1 :=
      pos_cSucc_of_ne (base := A) (a := y) (Ne.symm hA_ne_yplus)
    omega

/-- **Bigalke–Jung (1979), Lemma 6, first orientation.** Let `a,b` and `c,c'`
be consecutive attachment pairs of one component `H`, with `c ≠ a`, and let
`y` lie in the open segment from `c` to `c'`. Under `AlphaLe G (|AttSet| + 1)`,
any arc from `u_a = cyc (cSucc a)` to `cyc y` implies `u_a ≠ w_b` and yields
an arc from `w_{c'} = cyc (cPred c')` to some successor `u_l` lying on the
closed cycle arc `C[u_{c'}, u_a]`. -/
theorem lemma6 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b c c' y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (hy : OnOpen c c' y)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1)) :
    cyc (cSucc a) ≠ cyc (cPred b) ∧
      ∃ l : Fin L, AttIdx G cyc H l ∧
        fdist (cSucc c') (cSucc l) ≤ fdist (cSucc c') (cSucc a) ∧
        Nonempty (Arc G cyc H (cyc (cPred c')) (cyc (cSucc l))) := by
  have hne : cyc (cSucc a) ≠ cyc (cPred b) := by
    intro hEq
    exact false_of_u_a_eq_w_b hmax hconn hdisj hnext hcnext hca halpha hy B hEq
  have hlow : pos c (cSucc c') ≤ pos c (cSucc a) := by
    obtain ⟨h1, h2, _⟩ :=
      pos_target_ge_of_next hmax hconn hdisj hnext hcnext hca
    change fdist c (cSucc c') ≤ fdist c (cSucc a)
    omega
  have htarget :
      ∃ l : Fin L, AttIdx G cyc H l ∧
        fdist (cSucc c') (cSucc l) ≤ fdist (cSucc c') (cSucc a) ∧
        Nonempty (Arc G cyc H (cyc (cPred c')) (cyc (cSucc l))) :=
    exists_target_arc hmax hconn hdisj hnext hcnext halpha
      (pos c (cPred c') - pos c y) a y hnext.att_a hy B hlow (le_refl _) rfl
  exact ⟨hne, htarget⟩

/-- **Bigalke–Jung (1979), Lemma 6′, symmetric orientation.** For consecutive
attachment pairs `a,b` and `c,c'` with `c ≠ a`, any arc from
`w_b = cyc (cPred b)` to a point of the open segment `c,c'` implies
`u_a ≠ w_b` and yields an arc from `u_c = cyc (cSucc c)` to some predecessor
`w_l = cyc (cPred l)` lying on the closed cycle arc `C[w_b, w_c]`. -/
theorem lemma6' {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b c c' y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (hy : OnOpen c c' y)
    (B : Arc G cyc H (cyc (cPred b)) (cyc y))
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1)) :
    cyc (cSucc a) ≠ cyc (cPred b) ∧
      ∃ l : Fin L, AttIdx G cyc H l ∧
        fdist (cPred b) (cPred l) ≤ fdist (cPred b) (cPred c) ∧
        Nonempty (Arc G cyc H (cyc (cSucc c)) (cyc (cPred l))) := by
  classical
  let cycR : Fin L → V := fun k => cyc (revIdx k)
  have hmaxR : IsLongestCycle G L cycR := by
    refine ⟨?_, hmax.2⟩
    obtain ⟨hL, hinj, hadj⟩ := hmax.1
    refine ⟨hL, hinj.comp revIdx_injective, fun k => ?_⟩
    dsimp only [cycR]
    rw [revIdx_cSucc]
    simpa [cSucc_cPred] using (hadj (cPred (revIdx k))).symm
  have hdisjR : ∀ x ∈ H, ∀ k : Fin L, x ≠ cycR k := by
    intro x hx k hkx
    exact hdisj x hx (revIdx k) hkx
  have hnextR : IsNextAtt G cycR H (revIdx b) (revIdx a) :=
    isNextAtt_revIdx hnext
  have hcnextR : IsNextAtt G cycR H (revIdx c') (revIdx c) :=
    isNextAtt_revIdx hcnext
  have hcaR : revIdx c' ≠ revIdx b := by
    intro heq
    exact IsNextAtt.end_ne_of_next hnext hcnext hca (revIdx_injective heq)
  have hyR : OnOpen (revIdx c') (revIdx c) (revIdx y) :=
    onOpen_revIdx_iff.mpr hy
  have hcardR : (AttSet G cycR H).card = (AttSet G cyc H).card :=
    card_AttSet_revIdx cyc H
  have halphaR : AlphaLe G ((AttSet G cycR H).card + 1) := by
    rw [hcardR]
    exact halpha
  have hstartR : cycR (cSucc (revIdx b)) = cyc (cPred b) := by
    dsimp only [cycR]
    rw [revIdx_cSucc, revIdx_involutive]
  have hendR : cycR (revIdx y) = cyc y := by
    dsimp only [cycR]
    rw [revIdx_involutive]
  let BR : Arc G cycR H (cycR (cSucc (revIdx b))) (cycR (revIdx y)) := by
    rw [hstartR, hendR]
    exact arc_reindexRev B
  have h6 := lemma6 hmaxR hconn hdisjR hnextR hcnextR hcaR hyR BR halphaR
  have hRpredA : cycR (cPred (revIdx a)) = cyc (cSucc a) := by
    dsimp only [cycR]
    have h := cSucc_revIdx (revIdx a)
    simp only [revIdx_involutive] at h
    exact congrArg cyc h.symm
  have hneR : cyc (cPred b) ≠ cyc (cSucc a) := by
    simpa [hstartR, hRpredA] using h6.1
  have hne : cyc (cSucc a) ≠ cyc (cPred b) := hneR.symm
  obtain ⟨lR, hlR, hdistR, hArcR⟩ := h6.2
  let l : Fin L := revIdx lR
  have hl : AttIdx G cyc H l := by
    exact (attIdx_revIdx_iff lR).mp hlR
  have hlR_eq : lR = revIdx l := by
    dsimp only [l]
    rw [revIdx_involutive]
  have hdistR' : fdist (cSucc (revIdx c)) (cSucc (revIdx l)) ≤
      fdist (cSucc (revIdx c)) (cSucc (revIdx b)) := by
    simpa [hlR_eq] using hdistR
  rw [cSucc_revIdx, cSucc_revIdx, cSucc_revIdx] at hdistR'
  rw [fdist_revIdx, fdist_revIdx] at hdistR'
  have hdistLe : fdist (cPred b) (cPred l) ≤ fdist (cPred b) (cPred c) :=
    fdist_le_of_fdist_right_le (cPred b) (cPred l) (cPred c) hdistR'
  have hArcStart : cycR (cPred (revIdx c)) = cyc (cSucc c) := by
    dsimp only [cycR]
    have h := cSucc_revIdx (revIdx c)
    simp only [revIdx_involutive] at h
    exact congrArg cyc h.symm
  have hArcEnd : cycR (cSucc lR) = cyc (cPred l) := by
    dsimp only [cycR]
    rw [revIdx_cSucc]
  have hArcOrig : Nonempty (Arc G cyc H (cyc (cSucc c)) (cyc (cPred l))) := by
    obtain ⟨AR⟩ := hArcR
    exact ⟨by
      simpa [cycR, revIdx_involutive, hArcStart, hArcEnd] using arc_reindexRev AR⟩
  exact ⟨hne, l, hl, hdistLe, hArcOrig⟩

end ProofGen.Conjecture199.BJCompLemma6
