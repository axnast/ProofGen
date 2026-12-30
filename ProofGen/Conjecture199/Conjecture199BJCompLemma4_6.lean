import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJCompLemma4
import ProofGen.Conjecture199.Conjecture199BJArcLemma2

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Lemma 4(6) (Module #48)

Component-level, arc-faithful formalization of Bigalke–Jung Lemma 4(6):

For consecutive attachments `a,b` of `H`, a strict interior vertex `x` of
`L_1 = C[u_a,w_b]`, and a strict interior vertex `y` of another segment
`L_i = C[u_c,w_{c'}]` (`i ≠ 1`), there is no arc from `cyc x` to `cyc y`,
assuming an arc `u_a → w_b` and `AlphaLe G (|AttSet| + 1)`.

The proof follows the paper:
1. `y⁺` is adjacent to some successor `u_j` of an attachment.
2. Two cyclic-order cases (`j` between `a` and `c`, or `j` after `c` or equal `a`)
   each yield a path `P` containing all cycle vertices with endpoints two
   attachments, closed through `H` by an `H`-path to a longer cycle.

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

namespace ProofGen.Conjecture199.BJCompLemma4_6

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompLemma1
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Step 1 of Lemma 4(6).** If `y` is a strict interior vertex of a segment
with consecutive attachments `c,c'`, then the successor `y⁺` is adjacent to
some successor `u_j = cyc (cSucc j)` of an attachment. -/
lemma exists_USucc_adj_of_inner_other {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {c c' y : Fin L} (hnext_c : IsNextAtt G cyc H c c')
    (hy : InInner c c' y)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1)) :
    ∃ j : Fin L, AttIdx G cyc H j ∧
      G.Adj (cyc (cSucc j)) (cyc (cSucc y)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd : 4 ≤ fdist c c' := hy.1
  have hp2 : 2 ≤ fdist c y := hy.2.1
  have hpy2 : fdist c y + 2 ≤ fdist c c' := hy.2.2
  have hcs_ne_c : cSucc y ≠ c := by
    intro hEq
    have hpred : y = cPred c := by
      have hc := congrArg cPred hEq
      simpa [cPred_cSucc] using hc
    have hpos_pred : fdist c (cPred c) = L - 1 :=
      pos_eq_pred_of_cSucc_eq_base hmax.1.1 (cSucc_cPred c)
    have hpos_y : fdist c y = L - 1 := by rw [hpred]; exact hpos_pred
    have hdlt : fdist c c' < L := fdist_lt c c'
    omega
  have hsucc_pos : fdist c (cSucc y) = fdist c y + 1 := by
    simpa [pos] using pos_cSucc_of_ne (base := c) (a := y) hcs_ne_c
  have hsucc_open : OnOpen c c' (cSucc y) := by
    unfold OnOpen
    rw [hsucc_pos]
    omega
  have hy_open : OnOpen c c' y := hy.onOpen
  have hys_notatt : ¬ AttIdx G cyc H (cSucc y) :=
    hnext_c.not_att_of_onOpen hsucc_open
  have hys_notU : cyc (cSucc y) ∉ USucc G cyc H := by
    intro hmem
    have hEq := (mem_USucc_iff_of_InSeg hcyc hmax hconn hdisj hnext_c hsucc_open).mp hmem
    -- `hEq : cSucc y = cSucc c`, contradicting `fdist c (cSucc y) ≥ 3`
    have hpos_c : fdist c (cSucc c) = 1 := by
      simpa [pos] using pos_cSucc_self hmax.1.1 c
    have hf : fdist c (cSucc y) = fdist c (cSucc c) := by rw [hEq]
    omega
  obtain ⟨h, hhH, _⟩ := hnext_c.att_a
  have hno_hys : ¬ G.Adj h (cyc (cSucc y)) := by
    intro hadj
    exact hys_notatt ⟨h, hhH, hadj.symm⟩
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hh_notU : h ∉ USucc G cyc H := by
    intro hmem
    rw [mem_USucc] at hmem
    obtain ⟨j, _, hceq⟩ := hmem
    exact hdisj h hhH (cSucc j) hceq.symm
  by_contra hex
  push Not at hex
  have hno_ysU : ∀ u ∈ USucc G cyc H, ¬ G.Adj (cyc (cSucc y)) u := by
    intro u hu hadj
    rw [mem_USucc] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    exact hex j hj hadj.symm
  have hSh_indep : G.IsIndepSet ((insert h (USucc G cyc H) : Finset V) : Set V) :=
    isIndepSet_insert_of_no_adj hU_indep (fun u hu hadj => by
      rw [mem_USucc] at hu
      obtain ⟨j, hj, rfl⟩ := hu
      have := att_no_adj_succ hmax hconn hdisj hj hhH
      exact this hadj)
  have hno_hU : ∀ w ∈ (insert h (USucc G cyc H) : Finset V),
      ¬ G.Adj (cyc (cSucc y)) w := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact fun hadj => hno_hys hadj.symm
    · exact hno_ysU w hw
  have hys_notS : cyc (cSucc y) ∉ (insert h (USucc G cyc H) : Finset V) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨(hdisj h hhH (cSucc y)).symm, hys_notU⟩
  have hS_indep : G.IsIndepSet
      ((insert (cyc (cSucc y)) (insert h (USucc G cyc H)) : Finset V) : Set V) :=
    isIndepSet_insert_of_no_adj hSh_indep hno_hU
  have hys_ne_h : cyc (cSucc y) ≠ h := (hdisj h hhH (cSucc y)).symm
  have hcardS : (insert (cyc (cSucc y)) (insert h (USucc G cyc H))).card =
      (AttSet G cyc H).card + 2 := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hys_ne_h, hys_notU⟩)]
    rw [Finset.card_insert_of_notMem hh_notU]
    rw [card_USucc_eq_AttSet hcyc]
  have hle := halpha (insert (cyc (cSucc y)) (insert h (USucc G cyc H))) hS_indep
  omega

/-- Advancing a vertex whose position is not already the last cycle position
increases its position by one. -/
lemma pos_cSucc_of_lt {L : ℕ} (hL : 3 ≤ L) {base t : Fin L}
    (h : pos base t + 1 < L) :
    pos base (cSucc t) = pos base t + 1 := by
  have hcs : cSucc t ≠ base := by
    intro heq
    have ht : t = cPred base := by
      have hc := congrArg cPred heq
      simpa [cPred_cSucc] using hc
    have hpred : pos base (cPred base) = L - 1 := by
      simpa [pos] using pos_eq_pred_of_cSucc_eq_base hL (base := base) (a := cPred base)
        (cSucc_cPred base)
    have : pos base t = L - 1 := by rw [ht]; exact hpred
    omega
  simpa [pos] using pos_cSucc_of_ne (base := base) (a := t) hcs

/-- Position of a strict interior vertex `y` of a segment `c,c'` relative to
another attachment `a ≠ c`: `py` lies strictly after `pc`, at distance at least
`2`, and is not the last cycle position. -/
lemma pos_inner_other {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a c c' y : Fin L} (ha : AttIdx G cyc H a)
    (hnext_c : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (hy : InInner c c' y) :
    pos a c < pos a y ∧ pos a c + 2 ≤ pos a y ∧ pos a y + 1 < L := by
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hy_not_att : ¬ AttIdx G cyc H y := hnext_c.not_att_of_onOpen hy.onOpen
  have hy_ne_c : y ≠ c := fun h => hy_not_att (h ▸ hnext_c.att_a)
  have hy_ne_a : y ≠ a := fun h => hy_not_att (h ▸ ha)
  have hpc_pos : 0 < pos a c := by
    simpa [pos] using fdist_pos_of_ne (Ne.symm hca)
  have hpy_pos : 0 < pos a y := by
    simpa [pos] using fdist_pos_of_ne (Ne.symm hy_ne_a)
  have hmin : fdist c c' ≤ fdist c a := hnext_c.min ha hca.symm
  have hpc_lt_py : pos a c < pos a y := by
    by_contra hnot
    have hne_pc_py : pos a y ≠ pos a c := fun h => hy_ne_c (pos_injective a h)
    have hpy_lt_pc : pos a y < pos a c := by omega
    have hfd_cy : fdist c y = L - pos a c + pos a y :=
      fdist_eq_wrap_of_pos_gt a c y hpy_lt_pc
    have hfd_ca : fdist c a = L - pos a c + pos a a :=
      fdist_eq_wrap_of_pos_gt a c a (by simpa [pos_self] using hpc_pos)
    rw [pos_self] at hfd_ca
    have hdy2 : 2 ≤ fdist c y := hy.2.1
    have hdly : fdist c y + 2 ≤ fdist c c' := hy.2.2
    omega
  have hpc_le_py : pos a c ≤ pos a y := le_of_lt hpc_lt_py
  have hfd_cy : fdist c y = pos a y - pos a c :=
    fdist_eq_sub_of_pos_le a c y hpc_le_py
  have hdy2 : 2 ≤ fdist c y := hy.2.1
  have hdly : fdist c y + 2 ≤ fdist c c' := hy.2.2
  have hfd_ca : fdist c a = L - pos a c + pos a a :=
    fdist_eq_wrap_of_pos_gt a c a (by simpa [pos_self] using hpc_pos)
  rw [pos_self] at hfd_ca
  refine ⟨hpc_lt_py, by omega, by omega⟩

/-- If `B1` starts at `cyc i` and `B2` starts at its successor `cyc (cSucc i)`
and their cycle endpoints are distinct, then the reversed tail of `B1` is
disjoint from the reversed tail of `B2`. -/
lemma arc_reverse_tail_disjoint_arc_reverse_tail_of_consec
    {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {i j1 j2 : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (B1 : Arc G cyc H (cyc i) (cyc j1))
    (B2 : Arc G cyc H (cyc (cSucc i)) (cyc j2))
    (hj : j1 ≠ j2) :
    B1.p.reverse.support.tail.Disjoint B2.p.reverse.support.tail := by
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hbase : B1.p.support.tail.Disjoint B2.p.support.tail :=
    arc_tail_disjoint_arc_of_consec hmax B1 B2 ⟨j1, rfl⟩ ⟨j2, rfl⟩
      (fun h => hj (hcyc h))
  rw [List.disjoint_left] at hbase ⊢
  intro z hz1 hz2
  by_cases hzC : Cmem cyc z
  · have h1 := arc_reverse_Cmem_of_mem_tail B1 ⟨i, rfl⟩ hz1 hzC
    have h2 := arc_reverse_Cmem_of_mem_tail B2 ⟨cSucc i, rfl⟩ hz2 hzC
    exact cSucc_ne_self hL i (hcyc (h2.symm.trans h1))
  · have hz1p : z ∈ B1.p.support.tail := by
      rw [mem_tail_iff_of_isPath B1.isPath]
      refine ⟨?_, ?_⟩
      · have hzS : z ∈ B1.p.reverse.support := List.mem_of_mem_tail hz1
        simpa using hzS
      · intro hEq
        exact hzC ⟨i, hEq.symm⟩
    have hz2p : z ∈ B2.p.support.tail := by
      rw [mem_tail_iff_of_isPath B2.isPath]
      refine ⟨?_, ?_⟩
      · have hzS : z ∈ B2.p.reverse.support := List.mem_of_mem_tail hz2
        simpa using hzS
      · intro hEq
        exact hzC ⟨cSucc i, hEq.symm⟩
    exact hbase hz1p hz2p

/-- Variant of `arc_reverse_tail_disjoint_arc_reverse_tail_of_consec` with the
start vertices given separately and propositional equalities to the cycle
successor positions. -/
lemma arc_reverse_tail_disjoint_arc_reverse_tail_of_consec'
    {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {i : Fin L} {u v : V} {j1 j2 : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (B1 : Arc G cyc H u (cyc j1))
    (B2 : Arc G cyc H v (cyc j2))
    (hu : u = cyc i) (hv : v = cyc (cSucc i))
    (hj : j1 ≠ j2) :
    B1.p.reverse.support.tail.Disjoint B2.p.reverse.support.tail := by
  subst hu
  subst hv
  exact arc_reverse_tail_disjoint_arc_reverse_tail_of_consec hmax B1 B2 hj

/-- **Lemma 4(6), case `1 < j ≤ i`.** An arc from the strict interior of the
first segment to the strict interior of a later segment contradicts
maximality of the cycle when the attachment successor adjacent to `y⁺` lies
between `a` and `c`. -/
lemma case1_false {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b c c' x y j : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (hx : InInner a b x) (hy : InInner c c' y)
    (B : Arc G cyc H (cyc x) (cyc y))
    (hj : AttIdx G cyc H j) (hja : j ≠ a)
    (hle : pos a j ≤ pos a c)
    (hadj : G.Adj (cyc (cSucc j)) (cyc (cSucc y))) : False := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd4 : 4 ≤ pos a b := by simpa [pos] using hx.1
  have hpx2 : 2 ≤ pos a x := by simpa [pos] using hx.2.1
  have hpxup : pos a x + 2 ≤ pos a b := by simpa [pos] using hx.2.2
  have hd_lt : pos a b < L := pos_lt a b
  have hpos_u1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hpos_w1 : pos a (cPred b) = pos a b - 1 := pos_cPred_of_ne hnext.ne
  have hx_ne_a : x ≠ a := hx.ne_zero
  have hpos_xpred : pos a (cPred x) = pos a x - 1 := pos_cPred_of_ne (Ne.symm hx_ne_a)
  have hpx_succ_lt : pos a x + 1 < L := by omega
  have hpos_xplus : pos a (cSucc x) = pos a x + 1 := pos_cSucc_of_lt hL hpx_succ_lt
  have hc_att : AttIdx G cyc H c := hcnext.att_a
  have hc_ge_b : pos a b ≤ pos a c := by
    have := hnext.min hc_att hca
    simpa [pos] using this
  obtain ⟨hpc_lt_py, hpc2_py, hpy_succ_lt⟩ :=
    pos_inner_other hmax hconn hdisj hnext.att_a hcnext hca hy
  have hpos_yplus : pos a (cSucc y) = pos a y + 1 := pos_cSucc_of_lt hL hpy_succ_lt
  have hpx_lt_py : pos a x < pos a y := by omega
  have hxj : pos a x + 2 ≤ pos a j := by
    have hjb : pos a b ≤ pos a j := by
      have := hnext.min hj hja
      simpa [pos] using this
    omega
  have hxplus_le_j : pos a (cSucc x) ≤ pos a j := by omega
  have hcsj_ne_a : cSucc j ≠ a := by
    intro hEq
    have ha' : AttIdx G cyc H (cSucc j) := by rw [hEq]; exact hnext.att_a
    exact false_of_att_consec hmax hconn hdisj hj ha'
  have hpos_uj : pos a (cSucc j) = pos a j + 1 := pos_cSucc_of_ne hcsj_ne_a
  have huj_le_y : pos a (cSucc j) ≤ pos a y := by omega
  have hpx_le_j : pos a x ≤ pos a j := by omega
  -- `H`-path from `j` to `a`
  obtain ⟨HP, zH, hzHP, hza, hzb, hzHmem⟩ :=
    exists_HPath hcyc hconn hdisj hnext.att_a hj hja.symm
  have hHP_len : 2 ≤ HP.p.length := HPath.length_ge_two HP hzHP hza hzb
  let Q : HPath G cyc H (cyc j) (cyc a) := HP.symm
  have hQ_len : 2 ≤ Q.p.length := by
    dsimp [Q, HPath.symm]
    rw [Walk.length_reverse]
    exact hHP_len
  -- arc `B'` between `u_1` and `x⁺`
  have hBp : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc x)) := by
    by_cases hxw : cSucc x = cPred b
    · rw [hxw]
      exact B0
    · have hnotpos : pos a (cSucc x) ≠ pos a (cPred b) := by
        intro hpeq
        exact hxw (pos_injective a hpeq)
      have hpx_up2 : pos a x + 1 + 2 ≤ pos a b := by
        have hnot : pos a x + 1 ≠ pos a b - 1 := by
          rw [← hpos_xplus, ← hpos_w1]
          exact hnotpos
        omega
      have hin : InInner a b (cSucc x) := by
        refine ⟨hd4, ?_, ?_⟩
        · change 2 ≤ pos a (cSucc x)
          omega
        · change pos a (cSucc x) + 2 ≤ pos a b
          omega
      have h4 := lemma4_4 hmax hconn hdisj hnext halpha B0 hin
      exact Arc.of_adj h4.2.symm
  -- path pieces
  let W1 : G.Walk (cyc a) (cyc (cSucc y)) :=
    (cycSegWalk hc (cSucc y) a).reverse
  let E2 : G.Walk (cyc (cSucc y)) (cyc (cSucc j)) := hadj.symm.toWalk
  let W3 : G.Walk (cyc (cSucc j)) (cyc y) := cycSegWalk hc (cSucc j) y
  let W23 : G.Walk (cyc (cSucc y)) (cyc y) := E2.append W3
  let BrevWalk : G.Walk (cyc y) (cyc x) := B.p.reverse
  let P5 : G.Walk (cyc x) (cyc (cSucc a)) :=
    (cycSegWalk hc (cSucc a) x).reverse
  let BpW : G.Walk (cyc (cSucc a)) (cyc (cSucc x)) := hBp.p
  let W7 : G.Walk (cyc (cSucc x)) (cyc j) := cycSegWalk hc (cSucc x) j
  let W57 : G.Walk (cyc (cSucc a)) (cyc j) := BpW.append W7
  -- membership facts
  have hW1_Cmem : ∀ z ∈ W1.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_reverse_tail_mem_Cmem hc (cSucc y) a hz
  have hW3_Cmem : ∀ z ∈ W3.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc (cSucc j) y hz
  have hW7_Cmem : ∀ z ∈ W7.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc (cSucc x) j hz
  have hP5_Cmem : ∀ z ∈ P5.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_reverse_tail_mem_Cmem hc (cSucc a) x hz
  have hW1_mem : ∀ t : Fin L,
      cyc t ∈ W1.support.tail ↔ pos a y + 1 ≤ pos a t := by
    intro t
    dsimp [W1]
    rw [mem_cycSegWalk_reverse_tail_pos_of_gt hc (base := a) (u := cSucc y) (v := a)
      (by rw [pos_self, hpos_yplus]; omega)]
    constructor
    · intro h
      rw [hpos_yplus, pos_self] at h
      omega
    · intro h
      left
      rw [hpos_yplus]
      omega
  have hW3_mem : ∀ t : Fin L,
      cyc t ∈ W3.support.tail ↔ pos a j + 1 < pos a t ∧ pos a t ≤ pos a y := by
    intro t
    dsimp [W3]
    rw [mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := cSucc j) (v := y) huj_le_y,
      hpos_uj]
  have hE2_tail : E2.support.tail = [cyc (cSucc j)] := by
    have hs : E2.support = [cyc (cSucc y), cyc (cSucc j)] := by
      dsimp [E2]
    rw [hs]
    rfl
  have hW23_tail : W23.support.tail = E2.support.tail ++ W3.support.tail :=
    support_tail_append_walk E2 W3
  have hW23_Cmem : ∀ z ∈ W23.support.tail, Cmem cyc z := by
    intro z hz
    rw [hW23_tail] at hz
    rw [List.mem_append] at hz
    rcases hz with hzE | hz3
    · rw [hE2_tail, List.mem_singleton] at hzE
      exact ⟨cSucc j, hzE.symm⟩
    · exact hW3_Cmem z hz3
  have hW23_mem : ∀ t : Fin L,
      cyc t ∈ W23.support.tail ↔ pos a j + 1 ≤ pos a t ∧ pos a t ≤ pos a y := by
    intro t
    rw [hW23_tail, List.mem_append, hE2_tail, List.mem_singleton]
    constructor
    · rintro (hEq | h3)
      · have ht : t = cSucc j := hcyc hEq
        rw [ht]
        constructor <;> omega
      · rw [hW3_mem t] at h3
        omega
    · rintro ⟨hlo, hhi⟩
      by_cases ht : t = cSucc j
      · left
        rw [ht]
      · right
        rw [hW3_mem t]
        have hne : pos a t ≠ pos a j + 1 := by
          intro hpeq
          apply ht
          apply pos_injective a
          rw [hpos_uj]
          exact hpeq
        omega
  have hP5_mem : ∀ t : Fin L,
      cyc t ∈ P5.support.tail ↔ 1 ≤ pos a t ∧ pos a t < pos a x := by
    intro t
    dsimp [P5]
    rw [mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) (u := cSucc a) (v := x)
      (by rw [hpos_u1]; omega), hpos_u1]
  have hW7_tail : W7.support.tail = (cycSegWalk hc (cSucc x) j).support.tail := rfl
  have hW7_mem : ∀ t : Fin L,
      cyc t ∈ W7.support.tail ↔ pos a x + 1 < pos a t ∧ pos a t ≤ pos a j := by
    intro t
    dsimp [W7]
    rw [mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := cSucc x) (v := j) hxplus_le_j,
      hpos_xplus]
  have hW57_tail : W57.support.tail = BpW.support.tail ++ W7.support.tail :=
    support_tail_append_walk BpW W7
  -- pathhood of the pieces
  have hE2p : E2.IsPath := by
    dsimp [E2]
    exact hadj.symm.isPath_toWalk
  have hW3p : W3.IsPath := by
    dsimp [W3]
    exact cycSegWalk_isPath hc (cSucc j) y
  have hW3_start : cyc (cSucc y) ∉ W3.support.tail := by
    rw [hW3_mem (cSucc y), hpos_yplus]
    omega
  have hE2_disj_W3 : E2.support.tail.Disjoint W3.support.tail := by
    rw [List.disjoint_left]
    intro z hzE hz3
    rw [hE2_tail, List.mem_singleton] at hzE
    subst hzE
    exact start_not_mem_tail hW3p hz3
  have hW23p : W23.IsPath :=
    isPath_append_of_tail_disjoint hE2p hW3p hW3_start hE2_disj_W3
  have hW1p : W1.IsPath := by
    dsimp [W1]
    exact (cycSegWalk_isPath hc (cSucc y) a).reverse
  have hP5p : P5.IsPath := by
    dsimp [P5]
    exact (cycSegWalk_isPath hc (cSucc a) x).reverse
  have hW7p : W7.IsPath := by
    dsimp [W7]
    exact cycSegWalk_isPath hc (cSucc x) j
  have hBpWp : BpW.IsPath := by
    dsimp [BpW]
    exact hBp.isPath
  have hBpW_disj_W7 : BpW.support.tail.Disjoint W7.support.tail := by
    refine arc_tail_disjoint_of_tail_C hBp ⟨cSucc x, rfl⟩ hW7_Cmem ?_
    rw [hW7_mem (cSucc x), hpos_xplus]
    omega
  have hW57p : W57.IsPath := by
    dsimp [W57]
    refine isPath_append_of_tail_disjoint hBpWp hW7p ?_ hBpW_disj_W7
    rw [hW7_mem (cSucc a), hpos_u1]
    omega
  -- arc length lower bounds
  have hxy_cyc_ne : cyc x ≠ cyc y := by
    intro hEq
    have hxy : x = y := hcyc hEq
    have := congrArg (pos a) hxy
    omega
  have hB_len : 1 ≤ B.p.length := by
    have := isPath_one_le_length_of_ne B.isPath hxy_cyc_ne
    omega
  have hu1_xplus_cyc_ne : cyc (cSucc a) ≠ cyc (cSucc x) := by
    intro hEq
    have hux : cSucc a = cSucc x := hcyc hEq
    have hpos := congrArg (pos a) hux
    rw [hpos_u1, hpos_xplus] at hpos
    omega
  have hBp_len : 1 ≤ hBp.p.length := by
    have := isPath_one_le_length_of_ne hBp.isPath hu1_xplus_cyc_ne
    omega
  -- the six-axis arithmetic: length bound
  have hW1_len : W1.length = L - (pos a y + 1) := by
    dsimp [W1]
    rw [Walk.length_reverse,
      cycSegWalk_length_eq_pos_wrap hc (base := a) (u := cSucc y) (v := a)
        (by rw [pos_self, hpos_yplus]; omega),
      hpos_yplus, pos_self]
    omega
  have hE2_len : E2.length = 1 := by
    dsimp [E2]
  have hW3_len : W3.length = pos a y - (pos a j + 1) := by
    dsimp [W3]
    rw [cycSegWalk_length_eq_pos_sub hc huj_le_y, hpos_uj]
  have hBrev_len : BrevWalk.length = B.p.length := by
    dsimp [BrevWalk]
    rw [Walk.length_reverse]
  have hP5_len : P5.length = pos a x - 1 := by
    dsimp [P5]
    rw [Walk.length_reverse,
      cycSegWalk_length_eq_pos_sub hc (base := a) (u := cSucc a) (v := x)
        (by rw [hpos_u1]; omega),
      hpos_u1]
  have hW7_len : W7.length = pos a j - (pos a x + 1) := by
    dsimp [W7]
    rw [cycSegWalk_length_eq_pos_sub hc hxplus_le_j, hpos_xplus]
  have hBpW_len : BpW.length = hBp.p.length := rfl
  have hlen : L < W1.length + W23.length + BrevWalk.length +
      P5.length + W57.length + Q.p.length := by
    have hW23_len : W23.length = 1 + W3.length := by
      dsimp [W23]
      rw [Walk.length_append, hE2_len]
    have hW57_len : W57.length = hBp.p.length + W7.length := by
      dsimp [W57, BpW]
      rw [Walk.length_append]
    rw [hW1_len, hW23_len, hBrev_len, hP5_len, hW57_len, hW3_len, hW7_len]
    omega
  have hlP : 1 < ((W1.append W23).append BrevWalk).length := by
    rw [Walk.length_append, Walk.length_append, Walk.length_append]
    have hW23_len : W23.length = 1 + W3.length := by
      dsimp [W23]
      rw [Walk.length_append, hE2_len]
    omega
  have hlQ : 1 < ((P5.append W57).append Q.p).length := by
    rw [Walk.length_append, Walk.length_append, Walk.length_append]
    omega
  -- tail disjointness facts
  have hx_not_W1 : cyc x ∉ W1.support.tail := by
    rw [hW1_mem x]
    omega
  have hxplus_not_W1 : cyc (cSucc x) ∉ W1.support.tail := by
    rw [hW1_mem (cSucc x), hpos_xplus]
    omega
  have ha_not_W1 : cyc a ∉ W1.support.tail := by
    rw [hW1_mem a, pos_self]
    omega
  have hx_not_W23 : cyc x ∉ W23.support.tail := by
    rw [hW23_mem x]
    omega
  have hxplus_not_W23 : cyc (cSucc x) ∉ W23.support.tail := by
    rw [hW23_mem (cSucc x), hpos_xplus]
    omega
  have ha_not_W23 : cyc a ∉ W23.support.tail := by
    rw [hW23_mem a, pos_self]
    omega
  have hx_not_P5 : cyc x ∉ P5.support.tail := by
    rw [hP5_mem x]
    omega
  have hxplus_not_P5 : cyc (cSucc x) ∉ P5.support.tail := by
    rw [hP5_mem (cSucc x), hpos_xplus]
    omega
  have ha_not_P5 : cyc a ∉ P5.support.tail := by
    rw [hP5_mem a, pos_self]
    omega
  have hx_not_W7 : cyc x ∉ W7.support.tail := by
    rw [hW7_mem x]
    omega
  have ha_not_W7 : cyc a ∉ W7.support.tail := by
    rw [hW7_mem a, pos_self]
    omega
  have hd12 : W1.support.tail.Disjoint W23.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := hW1_Cmem z hz1
    rw [hW1_mem t] at hz1
    rw [hW23_mem t] at hz2
    omega
  have hd13 : W1.support.tail.Disjoint BrevWalk.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hW1_Cmem hx_not_W1
    exact h.symm
  have hd14 : W1.support.tail.Disjoint P5.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz4
    obtain ⟨t, rfl⟩ := hW1_Cmem z hz1
    rw [hW1_mem t] at hz1
    rw [hP5_mem t] at hz4
    omega
  have hd15a : W1.support.tail.Disjoint BpW.support.tail := by
    have h := arc_tail_disjoint_of_tail_C hBp ⟨cSucc x, rfl⟩ hW1_Cmem hxplus_not_W1
    exact h.symm
  have hd15b : W1.support.tail.Disjoint W7.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz7
    obtain ⟨t, rfl⟩ := hW1_Cmem z hz1
    rw [hW1_mem t] at hz1
    rw [hW7_mem t] at hz7
    omega
  have hd15 : W1.support.tail.Disjoint W57.support.tail := by
    rw [hW57_tail, List.disjoint_append_right]
    exact ⟨hd15a, hd15b⟩
  have hd16 : W1.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hW1_Cmem ha_not_W1
    exact h.symm
  have hd23 : W23.support.tail.Disjoint BrevWalk.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hW23_Cmem hx_not_W23
    exact h.symm
  have hd24 : W23.support.tail.Disjoint P5.support.tail := by
    rw [List.disjoint_left]
    intro z hz23 hz5
    obtain ⟨t, rfl⟩ := hW23_Cmem z hz23
    rw [hW23_mem t] at hz23
    rw [hP5_mem t] at hz5
    omega
  have hd25a : W23.support.tail.Disjoint BpW.support.tail := by
    have h := arc_tail_disjoint_of_tail_C hBp ⟨cSucc x, rfl⟩ hW23_Cmem hxplus_not_W23
    exact h.symm
  have hd25b : W23.support.tail.Disjoint W7.support.tail := by
    rw [List.disjoint_left]
    intro z hz23 hz7
    obtain ⟨t, rfl⟩ := hW23_Cmem z hz23
    rw [hW23_mem t] at hz23
    rw [hW7_mem t] at hz7
    omega
  have hd25 : W23.support.tail.Disjoint W57.support.tail := by
    rw [hW57_tail, List.disjoint_append_right]
    exact ⟨hd25a, hd25b⟩
  have hd26 : W23.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hW23_Cmem ha_not_W23
    exact h.symm
  have hd34 : BrevWalk.support.tail.Disjoint P5.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hP5_Cmem hx_not_P5
  have hy_u1_ne : y ≠ cSucc a := by
    intro hEq
    have hpos := congrArg (pos a) hEq
    rw [hpos_u1] at hpos
    omega
  have hd35a : BrevWalk.support.tail.Disjoint BpW.support.tail := by
    have h := arc_reverse_tail_disjoint_arc_reverse_tail_of_consec hmax B hBp.symm
      (j1 := y) (j2 := cSucc a) hy_u1_ne
    simpa [BrevWalk, BpW, Arc.symm, Walk.reverse_reverse] using h
  have hd35b : BrevWalk.support.tail.Disjoint W7.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hW7_Cmem hx_not_W7
  have hd35 : BrevWalk.support.tail.Disjoint W57.support.tail := by
    rw [hW57_tail, List.disjoint_append_right]
    exact ⟨hd35a, hd35b⟩
  have hx_no_a_cyc : cyc x ≠ cyc a := by
    intro hEq
    exact hx_ne_a (hcyc hEq)
  have hd36 : BrevWalk.support.tail.Disjoint Q.p.support.tail :=
    arc_reverse_tail_disjoint_HPath_tail B Q hdisj ⟨x, rfl⟩ hx_no_a_cyc
  have hd45a : P5.support.tail.Disjoint BpW.support.tail := by
    have h := arc_tail_disjoint_of_tail_C hBp ⟨cSucc x, rfl⟩ hP5_Cmem hxplus_not_P5
    exact h.symm
  have hd45b : P5.support.tail.Disjoint W7.support.tail := by
    rw [List.disjoint_left]
    intro z hz5 hz7
    obtain ⟨t, rfl⟩ := hP5_Cmem z hz5
    rw [hP5_mem t] at hz5
    rw [hW7_mem t] at hz7
    omega
  have hd45 : P5.support.tail.Disjoint W57.support.tail := by
    rw [hW57_tail, List.disjoint_append_right]
    exact ⟨hd45a, hd45b⟩
  have hd46 : P5.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hP5_Cmem ha_not_P5
    exact h.symm
  have hxplus_no_a_cyc : cyc (cSucc x) ≠ cyc a := by
    intro hEq
    have hux : cSucc x = a := hcyc hEq
    have hpos := congrArg (pos a) hux
    rw [hpos_xplus, pos_self] at hpos
    omega
  have hd56a : BpW.support.tail.Disjoint Q.p.support.tail :=
    arc_tail_disjoint_HPath_tail hBp Q hdisj hxplus_no_a_cyc
  have hd56b : W7.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hW7_Cmem ha_not_W7
    exact h.symm
  have hd56 : W57.support.tail.Disjoint Q.p.support.tail := by
    rw [hW57_tail, List.disjoint_append_left]
    exact ⟨hd56a, hd56b⟩
  -- excluded endpoint conditions
  have hv02 : cyc a ∉ W23.support.tail := fun hz => ha_not_W23 hz
  have hv03 : cyc a ∉ BrevWalk.support.tail := by
    intro hz
    have h := arc_reverse_Cmem_of_mem_tail B ⟨x, rfl⟩ hz ⟨a, rfl⟩
    exact hx_ne_a (hcyc h).symm
  have hv35 : cyc x ∉ W57.support.tail := by
    intro hz
    rw [hW57_tail, List.mem_append] at hz
    rcases hz with hzb | hzw
    · have h := arc_Cmem_of_mem_tail hBp ⟨cSucc x, rfl⟩ hzb ⟨x, rfl⟩
      exact (cSucc_ne_self hL x) (hcyc h).symm 
    · exact hx_not_W7 hzw
  have hv36 : cyc x ∉ Q.p.support.tail := by
    intro hz
    have h := HPath.Cmem_of_mem_tail Q hdisj hz ⟨x, rfl⟩
    exact hx_ne_a (hcyc h)
  exact false_of_six_pieces hmax W1 W23 BrevWalk P5 W57 Q.p
    hW1p hW23p B.isPath.reverse hP5p hW57p Q.isPath
    hv02 hv03 hv35 hv36
    hd12 hd13 hd14 hd15 hd16
    hd23 hd24 hd25 hd26
    hd34 hd35 hd36
    hd45 hd46 hd56
    hlP hlQ hlen

/-- **Lemma 4(6), case `i < j ≤ r+1` (`j ≠ 1`).** An arc from the strict
interior of the first segment to the strict interior of another segment
contradicts maximality of the cycle when the attachment successor adjacent to
`y⁺` lies strictly after `c`. -/
lemma case2_gt_false {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b c c' x y j : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (hx : InInner a b x) (hy : InInner c c' y)
    (B : Arc G cyc H (cyc x) (cyc y))
    (hj : AttIdx G cyc H j)
    (hgt : pos a c < pos a j)
    (hadj : G.Adj (cyc (cSucc j)) (cyc (cSucc y))) : False := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd4 : 4 ≤ pos a b := by simpa [pos] using hx.1
  have hpx2 : 2 ≤ pos a x := by simpa [pos] using hx.2.1
  have hpxup : pos a x + 2 ≤ pos a b := by simpa [pos] using hx.2.2
  have hd_lt : pos a b < L := pos_lt a b
  have hpos_u1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hpos_w1 : pos a (cPred b) = pos a b - 1 := pos_cPred_of_ne hnext.ne
  have hx_ne_a : x ≠ a := hx.ne_zero
  have hpos_xpred : pos a (cPred x) = pos a x - 1 := pos_cPred_of_ne (Ne.symm hx_ne_a)
  have hpx_succ_lt : pos a x + 1 < L := by omega
  have hpos_xplus : pos a (cSucc x) = pos a x + 1 := pos_cSucc_of_lt hL hpx_succ_lt
  have hc_att : AttIdx G cyc H c := hcnext.att_a
  have hc_ge_b : pos a b ≤ pos a c := by
    have := hnext.min hc_att hca
    simpa [pos] using this
  obtain ⟨hpc_lt_py, hpc2_py, hpy_succ_lt⟩ :=
    pos_inner_other hmax hconn hdisj hnext.att_a hcnext hca hy
  have hpos_yplus : pos a (cSucc y) = pos a y + 1 := pos_cSucc_of_lt hL hpy_succ_lt
  have hpc_lt_pj : pos a c < pos a j := hgt
  have hpy_lt_pj : pos a y < pos a j := by
    have hjc : j ≠ c := by
      intro hEq
      rw [hEq] at hgt
      omega
    have hmin : fdist c c' ≤ fdist c j := hcnext.min hj hjc
    have hfd_cy : fdist c y = pos a y - pos a c :=
      fdist_eq_sub_of_pos_le a c y (le_of_lt hpc_lt_py)
    have hfd_cj : fdist c j = pos a j - pos a c :=
      fdist_eq_sub_of_pos_le a c j (le_of_lt hpc_lt_pj)
    have hdy : 2 ≤ fdist c y := hy.2.1
    have hdly : fdist c y + 2 ≤ fdist c c' := hy.2.2
    omega
  have hpy2_le_pj : pos a y + 2 ≤ pos a j := by
    have hjc : j ≠ c := by
      intro hEq
      rw [hEq] at hgt
      omega
    have hmin : fdist c c' ≤ fdist c j := hcnext.min hj hjc
    have hfd_cy : fdist c y = pos a y - pos a c :=
      fdist_eq_sub_of_pos_le a c y (le_of_lt hpc_lt_py)
    have hfd_cj : fdist c j = pos a j - pos a c :=
      fdist_eq_sub_of_pos_le a c j (le_of_lt hpc_lt_pj)
    have hdy : 2 ≤ fdist c y := hy.2.1
    have hdly : fdist c y + 2 ≤ fdist c c' := hy.2.2
    omega
  have hpos_yplus_le_j : pos a (cSucc y) ≤ pos a j := by omega
  have hx_lt_pj : pos a x < pos a j := by omega
  have hx_lt_py : pos a x < pos a y := by omega
  have hcsj_ne_a : cSucc j ≠ a := by
    intro hEq
    have ha' : AttIdx G cyc H (cSucc j) := by rw [hEq]; exact hnext.att_a
    exact false_of_att_consec hmax hconn hdisj hj ha'
  have hpos_uj : pos a (cSucc j) = pos a j + 1 := pos_cSucc_of_ne hcsj_ne_a
  have hxpred_lt_uj : pos a (cPred x) < pos a (cSucc j) := by omega
  have hxpred_le_w1 : pos a (cPred x) ≤ pos a (cPred b) := by omega
  have hx_le_w1 : pos a x ≤ pos a (cPred b) := by omega
  -- `H`-path from `j` to `b`
  have hbj_ne : b ≠ j := by
    intro hEq
    have hpos := congrArg (pos a) hEq
    omega
  obtain ⟨HP, zH, hzHP, hza, hzb, hzHmem⟩ :=
    exists_HPath hcyc hconn hdisj hnext.att_b hj hbj_ne
  have hHP_len : 2 ≤ HP.p.length := HPath.length_ge_two HP hzHP hza hzb
  let Q : HPath G cyc H (cyc j) (cyc b) := HP.symm
  have hQ_len : 2 ≤ Q.p.length := by
    dsimp [Q, HPath.symm]
    rw [Walk.length_reverse]
    exact hHP_len
  -- arc `B'` between `w_1` and `x⁻`
  have hBp : Arc G cyc H (cyc (cPred b)) (cyc (cPred x)) := by
    by_cases hxu : cPred x = cSucc a
    · rw [hxu]
      exact B0.symm
    · have hnotpos : pos a (cPred x) ≠ pos a (cSucc a) := by
        intro hpeq
        exact hxu (pos_injective a hpeq)
      have hpx_pred_ge2 : 2 ≤ pos a x - 1 := by
        rw [hpos_xpred, hpos_u1] at hnotpos
        omega
      have hpx_pred_up : pos a (cPred x) + 2 ≤ pos a b := by
        rw [hpos_xpred]
        omega
      have hin : InInner a b (cPred x) := by
        refine ⟨hd4, ?_, ?_⟩
        · change 2 ≤ pos a (cPred x)
          rw [hpos_xpred]
          exact hpx_pred_ge2
        · change pos a (cPred x) + 2 ≤ pos a b
          exact hpx_pred_up
      have h4 := lemma4_4 hmax hconn hdisj hnext halpha B0 hin
      exact Arc.of_adj h4.1.symm
  -- path pieces
  let W1 : G.Walk (cyc b) (cyc y) := cycSegWalk hc b y
  let BrevWalk : G.Walk (cyc y) (cyc x) := B.p.reverse
  let W3 : G.Walk (cyc x) (cyc (cPred b)) := cycSegWalk hc x (cPred b)
  let BpW : G.Walk (cyc (cPred b)) (cyc (cPred x)) := hBp.p
  let W5 : G.Walk (cyc (cPred x)) (cyc (cSucc j)) :=
    (cycSegWalk hc (cSucc j) (cPred x)).reverse
  let Q45 : G.Walk (cyc (cPred b)) (cyc (cSucc j)) := BpW.append W5
  let E5 : G.Walk (cyc (cSucc j)) (cyc (cSucc y)) := hadj.toWalk
  let W7 : G.Walk (cyc (cSucc y)) (cyc j) := cycSegWalk hc (cSucc y) j
  let W5e : G.Walk (cyc (cSucc j)) (cyc j) := E5.append W7
  -- membership facts
  have hW1_Cmem : ∀ z ∈ W1.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc b y hz
  have hW3_Cmem : ∀ z ∈ W3.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc x (cPred b) hz
  have hW5_Cmem : ∀ z ∈ W5.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_reverse_tail_mem_Cmem hc (cSucc j) (cPred x) hz
  have hW7_Cmem : ∀ z ∈ W7.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc (cSucc y) j hz
  have hW1_mem : ∀ t : Fin L,
      cyc t ∈ W1.support.tail ↔ pos a b < pos a t ∧ pos a t ≤ pos a y := by
    intro t
    dsimp [W1]
    rw [mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := b) (v := y)
      (by omega)]
  have hW3_mem : ∀ t : Fin L,
      cyc t ∈ W3.support.tail ↔ pos a x < pos a t ∧ pos a t ≤ pos a (cPred b) := by
    intro t
    dsimp [W3]
    rw [mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := x) (v := cPred b) hx_le_w1]
  have hW5_mem : ∀ t : Fin L,
      cyc t ∈ W5.support.tail ↔
        pos a (cSucc j) ≤ pos a t ∨ pos a t < pos a (cPred x) := by
    intro t
    dsimp [W5]
    rw [mem_cycSegWalk_reverse_tail_pos_of_gt hc (base := a) (u := cSucc j)
      (v := cPred x) hxpred_lt_uj]
  have hBp_tail : BpW.support.tail = hBp.p.support.tail := rfl
  have hQ45_tail : Q45.support.tail = BpW.support.tail ++ W5.support.tail :=
    support_tail_append_walk BpW W5
  have hE5_sup : E5.support = [cyc (cSucc j), cyc (cSucc y)] := by
    dsimp [E5]
  have hE5_tail : E5.support.tail = [cyc (cSucc y)] := by
    rw [hE5_sup]
    rfl
  have hW5e_tail : W5e.support.tail = E5.support.tail ++ W7.support.tail :=
    support_tail_append_walk E5 W7
  have hW7_mem : ∀ t : Fin L,
      cyc t ∈ W7.support.tail ↔ pos a (cSucc y) < pos a t ∧ pos a t ≤ pos a j := by
    intro t
    dsimp [W7]
    rw [mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := cSucc y) (v := j)
      hpos_yplus_le_j]
  have hW5e_Cmem : ∀ z ∈ W5e.support.tail, Cmem cyc z := by
    intro z hz
    rw [hW5e_tail] at hz
    rw [List.mem_append] at hz
    rcases hz with hzE | hz7
    · rw [hE5_tail, List.mem_singleton] at hzE
      exact ⟨cSucc y, hzE.symm⟩
    · exact hW7_Cmem z hz7
  have hW5e_mem : ∀ t : Fin L,
      cyc t ∈ W5e.support.tail ↔ pos a (cSucc y) ≤ pos a t ∧ pos a t ≤ pos a j := by
    intro t
    rw [hW5e_tail, List.mem_append, hE5_tail, List.mem_singleton]
    constructor
    · rintro (hEq | h7)
      · have ht : t = cSucc y := hcyc hEq
        rw [ht]
        constructor <;> omega
      · rw [hW7_mem t] at h7
        omega
    · rintro ⟨hlo, hhi⟩
      by_cases ht : t = cSucc y
      · left
        rw [ht]
      · right
        rw [hW7_mem t]
        have hne : pos a t ≠ pos a (cSucc y) := by
          intro hpeq
          apply ht
          exact pos_injective a hpeq
        omega
  -- pathhood
  have hW1p : W1.IsPath := by
    dsimp [W1]
    exact cycSegWalk_isPath hc b y
  have hW3p : W3.IsPath := by
    dsimp [W3]
    exact cycSegWalk_isPath hc x (cPred b)
  have hW5p : W5.IsPath := by
    dsimp [W5]
    exact (cycSegWalk_isPath hc (cSucc j) (cPred x)).reverse
  have hBpWp : BpW.IsPath := by
    dsimp [BpW]
    exact hBp.isPath
  have hBpW_disj_W5 : BpW.support.tail.Disjoint W5.support.tail := by
    refine arc_tail_disjoint_of_tail_C hBp ⟨cPred x, rfl⟩ hW5_Cmem ?_
    rw [hW5_mem (cPred x), hpos_xpred]
    omega
  have hQ45p : Q45.IsPath := by
    dsimp [Q45]
    refine isPath_append_of_tail_disjoint hBpWp hW5p ?_ hBpW_disj_W5
    rw [hW5_mem (cPred b), hpos_w1]
    omega
  have hW7p : W7.IsPath := by
    dsimp [W7]
    exact cycSegWalk_isPath hc (cSucc y) j
  have hE5p : E5.IsPath := by
    dsimp [E5]
    exact hadj.isPath_toWalk
  have hE5_disj_W7 : E5.support.tail.Disjoint W7.support.tail := by
    rw [List.disjoint_left]
    intro z hzE hz7
    rw [hE5_tail, List.mem_singleton] at hzE
    subst hzE
    exact start_not_mem_tail hW7p hz7
  have hW5ep : W5e.IsPath := by
    dsimp [W5e]
    refine isPath_append_of_tail_disjoint hE5p hW7p ?_ hE5_disj_W7
    rw [hW7_mem (cSucc j), hpos_uj]
    omega
  -- lengths
  have hxy_cyc_ne : cyc x ≠ cyc y := by
    intro hEq
    have hxy : x = y := hcyc hEq
    have := congrArg (pos a) hxy
    omega
  have hB_len : 1 ≤ B.p.length := by
    have := isPath_one_le_length_of_ne B.isPath hxy_cyc_ne
    omega
  have hw1_xpred_cyc_ne : cyc (cPred b) ≠ cyc (cPred x) := by
    intro hEq
    have hux : cPred b = cPred x := hcyc hEq
    have hpos := congrArg (pos a) hux
    rw [hpos_w1, hpos_xpred] at hpos
    omega
  have hBp_len : 1 ≤ hBp.p.length := by
    have := isPath_one_le_length_of_ne hBp.isPath hw1_xpred_cyc_ne
    omega
  have hW1_len : W1.length = pos a y - pos a b := by
    dsimp [W1]
    rw [cycSegWalk_length_eq_pos_sub hc (base := a) (u := b) (v := y)
      (by omega)]
  have hBrev_len : BrevWalk.length = B.p.length := by
    dsimp [BrevWalk]
    rw [Walk.length_reverse]
  have hW3_len : W3.length = pos a (cPred b) - pos a x := by
    dsimp [W3]
    rw [cycSegWalk_length_eq_pos_sub hc (base := a) (u := x) (v := cPred b) hx_le_w1]
  have hW5_len : W5.length = L - pos a (cSucc j) + pos a (cPred x) := by
    dsimp [W5]
    rw [Walk.length_reverse,
      cycSegWalk_length_eq_pos_wrap hc (base := a) (u := cSucc j) (v := cPred x)
        hxpred_lt_uj]
  have hE5_len : E5.length = 1 := by
    dsimp [E5]
  have hW7_len : W7.length = pos a j - pos a (cSucc y) := by
    dsimp [W7]
    rw [cycSegWalk_length_eq_pos_sub hc (base := a) (u := cSucc y) (v := j)
      hpos_yplus_le_j]
  have hlen : L < W1.length + BrevWalk.length + W3.length +
      Q45.length + W5e.length + Q.p.length := by
    have hQ45_len : Q45.length = hBp.p.length + W5.length := by
      dsimp [Q45]
      rw [Walk.length_append]
    have hW5e_len : W5e.length = 1 + W7.length := by
      dsimp [W5e]
      rw [Walk.length_append, hE5_len]
    rw [hW1_len, hBrev_len, hW3_len, hQ45_len, hW5e_len, hW5_len, hW7_len,
      hpos_w1, hpos_xpred, hpos_uj, hpos_yplus]
    have hpj_lt : pos a j < L := pos_lt a j
    omega
  have hlP : 1 < ((W1.append BrevWalk).append W3).length := by
    simp only [Walk.length_append]
    omega
  have hlQ : 1 < ((Q45.append W5e).append Q.p).length := by
    simp only [Walk.length_append]
    have hW5e_len : W5e.length = 1 + W7.length := by
      dsimp [W5e]
      rw [Walk.length_append, hE5_len]
    omega
  -- not-in-tail facts
  have hx_not_W1 : cyc x ∉ W1.support.tail := by
    rw [hW1_mem x]
    omega
  have hb_not_W1 : cyc b ∉ W1.support.tail := by
    rw [hW1_mem b]
    omega
  have hx_not_W3 : cyc x ∉ W3.support.tail := by
    rw [hW3_mem x]
    omega
  have hb_not_W3 : cyc b ∉ W3.support.tail := by
    rw [hW3_mem b, hpos_w1]
    omega
  have hxpred_not_W1 : cyc (cPred x) ∉ W1.support.tail := by
    rw [hW1_mem (cPred x), hpos_xpred]
    omega
  have hxpred_not_W3 : cyc (cPred x) ∉ W3.support.tail := by
    rw [hW3_mem (cPred x), hpos_xpred]
    omega
  have hxpred_not_W5e : cyc (cPred x) ∉ W5e.support.tail := by
    rw [hW5e_mem (cPred x), hpos_xpred, hpos_yplus]
    omega
  have hw1_not_W5e : cyc (cPred b) ∉ W5e.support.tail := by
    rw [hW5e_mem (cPred b), hpos_w1, hpos_yplus]
    omega
  have hx_not_W5 : cyc x ∉ W5.support.tail := by
    rw [hW5_mem x]
    omega
  have hx_not_W5e : cyc x ∉ W5e.support.tail := by
    rw [hW5e_mem x, hpos_yplus]
    omega
  have hb_not_W5 : cyc b ∉ W5.support.tail := by
    rw [hW5_mem b]
    omega
  have hb_not_W5e : cyc b ∉ W5e.support.tail := by
    rw [hW5e_mem b, hpos_yplus]
    omega
  -- tail disjointness
  have hd12 : W1.support.tail.Disjoint BrevWalk.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hW1_Cmem hx_not_W1
    exact h.symm
  have hd13 : W1.support.tail.Disjoint W3.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz3
    obtain ⟨t, rfl⟩ := hW1_Cmem z hz1
    rw [hW1_mem t] at hz1
    rw [hW3_mem t] at hz3
    omega
  have hd14a : W1.support.tail.Disjoint BpW.support.tail := by
    have h := arc_tail_disjoint_of_tail_C hBp ⟨cPred x, rfl⟩ hW1_Cmem hxpred_not_W1
    exact h.symm
  have hd14b : W1.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz5
    obtain ⟨t, rfl⟩ := hW1_Cmem z hz1
    rw [hW1_mem t] at hz1
    rw [hW5_mem t] at hz5
    omega
  have hd14 : W1.support.tail.Disjoint Q45.support.tail := by
    rw [hQ45_tail, List.disjoint_append_right]
    exact ⟨hd14a, hd14b⟩
  have hd15 : W1.support.tail.Disjoint W5e.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz5e
    obtain ⟨t, rfl⟩ := hW1_Cmem z hz1
    rw [hW1_mem t] at hz1
    rw [hW5e_mem t] at hz5e
    omega
  have hd16 : W1.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hW1_Cmem hb_not_W1
    exact h.symm
  have hd23 : BrevWalk.support.tail.Disjoint W3.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hW3_Cmem hx_not_W3
  have hy_w1_ne : y ≠ cPred b := by
    intro hEq
    have hpos := congrArg (pos a) hEq
    rw [hpos_w1] at hpos
    omega
  have hd24a : BrevWalk.support.tail.Disjoint BpW.support.tail := by
    have h := arc_reverse_tail_disjoint_arc_reverse_tail_of_consec' hmax
      (i := cPred x) (u := cyc (cPred x)) (v := cyc x) (j1 := cPred b) (j2 := y)
      hBp.symm B rfl (congrArg cyc (cSucc_cPred x).symm) hy_w1_ne.symm
    have h' : BpW.support.tail.Disjoint BrevWalk.support.tail := by
      simpa [BpW, BrevWalk, Arc.symm, Walk.reverse_reverse] using h
    exact h'.symm
  have hd24b : BrevWalk.support.tail.Disjoint W5.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hW5_Cmem hx_not_W5
  have hd24 : BrevWalk.support.tail.Disjoint Q45.support.tail := by
    rw [hQ45_tail, List.disjoint_append_right]
    exact ⟨hd24a, hd24b⟩
  have hd25 : BrevWalk.support.tail.Disjoint W5e.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hW5e_Cmem hx_not_W5e
  have hx_b_cyc_ne : cyc x ≠ cyc b := by
    intro hEq
    have hxb : x = b := hcyc hEq
    have hpos := congrArg (pos a) hxb
    omega
  have hd26 : BrevWalk.support.tail.Disjoint Q.p.support.tail :=
    arc_reverse_tail_disjoint_HPath_tail B Q hdisj ⟨x, rfl⟩ hx_b_cyc_ne
  have hd34a : W3.support.tail.Disjoint BpW.support.tail := by
    have h := arc_tail_disjoint_of_tail_C hBp ⟨cPred x, rfl⟩ hW3_Cmem hxpred_not_W3
    exact h.symm
  have hd34b : W3.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz3 hz5
    obtain ⟨t, rfl⟩ := hW3_Cmem z hz3
    rw [hW3_mem t] at hz3
    rw [hW5_mem t] at hz5
    omega
  have hd34 : W3.support.tail.Disjoint Q45.support.tail := by
    rw [hQ45_tail, List.disjoint_append_right]
    exact ⟨hd34a, hd34b⟩
  have hd35 : W3.support.tail.Disjoint W5e.support.tail := by
    rw [List.disjoint_left]
    intro z hz3 hz5e
    obtain ⟨t, rfl⟩ := hW3_Cmem z hz3
    rw [hW3_mem t] at hz3
    rw [hW5e_mem t] at hz5e
    omega
  have hd36 : W3.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hW3_Cmem hb_not_W3
    exact h.symm
  have hd45a : BpW.support.tail.Disjoint W5e.support.tail :=
    arc_tail_disjoint_of_tail_C hBp ⟨cPred x, rfl⟩ hW5e_Cmem hxpred_not_W5e
  have hd45b : W5.support.tail.Disjoint W5e.support.tail := by
    rw [List.disjoint_left]
    intro z hz5 hz5e
    obtain ⟨t, rfl⟩ := hW5_Cmem z hz5
    rw [hW5_mem t] at hz5
    rw [hW5e_mem t] at hz5e
    omega
  have hd45 : Q45.support.tail.Disjoint W5e.support.tail := by
    rw [hQ45_tail, List.disjoint_append_left]
    exact ⟨hd45a, hd45b⟩
  have hxpred_b_cyc_ne : cyc (cPred x) ≠ cyc b := by
    intro hEq
    have hxb : cPred x = b := hcyc hEq
    have hpos := congrArg (pos a) hxb
    rw [hpos_xpred] at hpos
    omega
  have hd46a : BpW.support.tail.Disjoint Q.p.support.tail :=
    arc_tail_disjoint_HPath_tail hBp Q hdisj hxpred_b_cyc_ne
  have hd46b : W5.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hW5_Cmem hb_not_W5
    exact h.symm
  have hd46 : Q45.support.tail.Disjoint Q.p.support.tail := by
    rw [hQ45_tail, List.disjoint_append_left]
    exact ⟨hd46a, hd46b⟩
  have hd56 : W5e.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hW5e_Cmem hb_not_W5e
    exact h.symm
  -- start conditions
  have hv02 : cyc b ∉ BrevWalk.support.tail := by
    intro hz
    have h := arc_reverse_Cmem_of_mem_tail B ⟨x, rfl⟩ hz ⟨b, rfl⟩
    have hxb : b = x := hcyc h
    have hpos := congrArg (pos a) hxb
    omega
  have hv03 : cyc b ∉ W3.support.tail := hb_not_W3
  have hv35 : cyc (cPred b) ∉ W5e.support.tail := hw1_not_W5e
  have hv36 : cyc (cPred b) ∉ Q.p.support.tail := by
    intro hz
    have h := HPath.Cmem_of_mem_tail Q hdisj hz ⟨cPred b, rfl⟩
    have hcb : cPred b = b := hcyc h
    have hpos := congrArg (pos a) hcb
    rw [hpos_w1] at hpos
    omega
  exact false_of_six_pieces hmax W1 BrevWalk W3 Q45 W5e Q.p
    hW1p B.isPath.reverse hW3p hQ45p hW5ep Q.isPath
    hv02 hv03 hv35 hv36
    hd12 hd13 hd14 hd15 hd16
    hd23 hd24 hd25 hd26
    hd34 hd35 hd36
    hd45 hd46 hd56
    hlP hlQ hlen

/-- **Lemma 4(6), case `j = a` (wrapping).** An arc from the strict interior of
the first segment to the strict interior of another segment contradicts
maximality of the cycle when the attachment successor adjacent to `y⁺` is
`cSucc a` itself. -/
lemma case2_eq_false {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b c c' x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (hx : InInner a b x) (hy : InInner c c' y)
    (B : Arc G cyc H (cyc x) (cyc y))
    (hadj : G.Adj (cyc (cSucc a)) (cyc (cSucc y))) : False := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd4 : 4 ≤ pos a b := by simpa [pos] using hx.1
  have hpx2 : 2 ≤ pos a x := by simpa [pos] using hx.2.1
  have hpxup : pos a x + 2 ≤ pos a b := by simpa [pos] using hx.2.2
  have hd_lt : pos a b < L := pos_lt a b
  have hpos_u1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hpos_w1 : pos a (cPred b) = pos a b - 1 := pos_cPred_of_ne hnext.ne
  have hx_ne_a : x ≠ a := hx.ne_zero
  have hpos_xpred : pos a (cPred x) = pos a x - 1 := pos_cPred_of_ne (Ne.symm hx_ne_a)
  have hc_att : AttIdx G cyc H c := hcnext.att_a
  have hc_ge_b : pos a b ≤ pos a c := by
    simpa [pos] using hnext.min hc_att hca
  obtain ⟨hpc_lt_py, hpc2_py, hpy_succ_lt⟩ :=
    pos_inner_other hmax hconn hdisj hnext.att_a hcnext hca hy
  have hpos_yplus : pos a (cSucc y) = pos a y + 1 := pos_cSucc_of_lt hL hpy_succ_lt
  have hx_lt_py : pos a x < pos a y := by omega
  have huxpred_le : pos a (cSucc a) ≤ pos a (cPred x) := by
    rw [hpos_u1, hpos_xpred]
    omega
  have hxpred_le_w1 : pos a (cPred x) ≤ pos a (cPred b) := by omega
  have hx_le_w1 : pos a x ≤ pos a (cPred b) := by omega
  have hpy_lt : pos a y < L := by omega
  -- `H`-path from `a` to `b`
  obtain ⟨HP, zH, hzHP, hza, hzb, hzHmem⟩ :=
    exists_HPath hcyc hconn hdisj hnext.att_a hnext.att_b hnext.ne
  let Q : HPath G cyc H (cyc a) (cyc b) := HP
  have hQ_len : 2 ≤ Q.p.length := HPath.length_ge_two Q hzHP hza hzb
  -- arc `B'` between `w_1` and `x⁻`
  have hBp : Arc G cyc H (cyc (cPred b)) (cyc (cPred x)) := by
    by_cases hxu : cPred x = cSucc a
    · rw [hxu]
      exact B0.symm
    · have hnotpos : pos a (cPred x) ≠ pos a (cSucc a) := by
        intro hpeq
        exact hxu (pos_injective a hpeq)
      have hpx_pred_ge2 : 2 ≤ pos a x - 1 := by
        rw [hpos_xpred, hpos_u1] at hnotpos
        omega
      have hpx_pred_up : pos a (cPred x) + 2 ≤ pos a b := by
        rw [hpos_xpred]
        omega
      have hin : InInner a b (cPred x) := by
        refine ⟨hd4, ?_, ?_⟩
        · change 2 ≤ pos a (cPred x)
          rw [hpos_xpred]
          exact hpx_pred_ge2
        · change pos a (cPred x) + 2 ≤ pos a b
          exact hpx_pred_up
      have h4 := lemma4_4 hmax hconn hdisj hnext halpha B0 hin
      exact Arc.of_adj h4.1.symm
  -- path pieces
  let W1 : G.Walk (cyc b) (cyc y) := cycSegWalk hc b y
  let BrevWalk : G.Walk (cyc y) (cyc x) := B.p.reverse
  let W3 : G.Walk (cyc x) (cyc (cPred b)) := cycSegWalk hc x (cPred b)
  let BpW : G.Walk (cyc (cPred b)) (cyc (cPred x)) := hBp.p
  let W5 : G.Walk (cyc (cPred x)) (cyc (cSucc a)) :=
    (cycSegWalk hc (cSucc a) (cPred x)).reverse
  let Q45 : G.Walk (cyc (cPred b)) (cyc (cSucc a)) := BpW.append W5
  let E5 : G.Walk (cyc (cSucc a)) (cyc (cSucc y)) := hadj.toWalk
  let W7 : G.Walk (cyc (cSucc y)) (cyc a) := cycSegWalk hc (cSucc y) a
  let W5e : G.Walk (cyc (cSucc a)) (cyc a) := E5.append W7
  -- membership facts
  have hW1_Cmem : ∀ z ∈ W1.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc b y hz
  have hW3_Cmem : ∀ z ∈ W3.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc x (cPred b) hz
  have hW5_Cmem : ∀ z ∈ W5.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_reverse_tail_mem_Cmem hc (cSucc a) (cPred x) hz
  have hW7_Cmem : ∀ z ∈ W7.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc (cSucc y) a hz
  have hW1_mem : ∀ t : Fin L,
      cyc t ∈ W1.support.tail ↔ pos a b < pos a t ∧ pos a t ≤ pos a y := by
    intro t
    dsimp [W1]
    rw [mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := b) (v := y) (by omega)]
  have hW3_mem : ∀ t : Fin L,
      cyc t ∈ W3.support.tail ↔ pos a x < pos a t ∧ pos a t ≤ pos a (cPred b) := by
    intro t
    dsimp [W3]
    rw [mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := x) (v := cPred b) hx_le_w1]
  have hW5_mem : ∀ t : Fin L,
      cyc t ∈ W5.support.tail ↔ 1 ≤ pos a t ∧ pos a t < pos a (cPred x) := by
    intro t
    dsimp [W5]
    rw [mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) (u := cSucc a)
      (v := cPred x) huxpred_le, hpos_u1]
  have hQ45_tail : Q45.support.tail = BpW.support.tail ++ W5.support.tail :=
    support_tail_append_walk BpW W5
  have hE5_sup : E5.support = [cyc (cSucc a), cyc (cSucc y)] := by
    dsimp [E5]
  have hE5_tail : E5.support.tail = [cyc (cSucc y)] := by
    rw [hE5_sup]
    rfl
  have hW7_mem : ∀ t : Fin L,
      cyc t ∈ W7.support.tail ↔ pos a (cSucc y) < pos a t ∨ pos a t = 0 := by
    intro t
    dsimp [W7]
    have hwrap : pos a a < pos a (cSucc y) := by
      rw [pos_self, hpos_yplus]
      omega
    rw [mem_cycSegWalk_tail_pos_of_gt hc (base := a) (u := cSucc y) (v := a) hwrap,
      pos_self]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by omega)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by omega)
  have hW5e_tail : W5e.support.tail = E5.support.tail ++ W7.support.tail :=
    support_tail_append_walk E5 W7
  have hW5e_Cmem : ∀ z ∈ W5e.support.tail, Cmem cyc z := by
    intro z hz
    rw [hW5e_tail, List.mem_append] at hz
    rcases hz with hzE | hz7
    · rw [hE5_tail, List.mem_singleton] at hzE
      exact ⟨cSucc y, hzE.symm⟩
    · exact hW7_Cmem z hz7
  have hW5e_mem : ∀ t : Fin L,
      cyc t ∈ W5e.support.tail ↔ pos a (cSucc y) ≤ pos a t ∨ pos a t = 0 := by
    intro t
    rw [hW5e_tail, List.mem_append, hE5_tail, List.mem_singleton]
    constructor
    · rintro (hEq | h7)
      · have ht : t = cSucc y := hcyc hEq
        left
        rw [ht]
      · rw [hW7_mem t] at h7
        rcases h7 with hgt | h0
        · left
          omega
        · right
          exact h0
    · rintro (hle | h0)
      · by_cases heq : pos a t = pos a (cSucc y)
        · left
          exact congrArg cyc (pos_injective a heq)
        · right
          rw [hW7_mem t]
          left
          omega
      · right
        rw [hW7_mem t]
        right
        exact h0
  -- pathhood
  have hW1p : W1.IsPath := by
    dsimp [W1]
    exact cycSegWalk_isPath hc b y
  have hW3p : W3.IsPath := by
    dsimp [W3]
    exact cycSegWalk_isPath hc x (cPred b)
  have hW5p : W5.IsPath := by
    dsimp [W5]
    exact (cycSegWalk_isPath hc (cSucc a) (cPred x)).reverse
  have hBpWp : BpW.IsPath := by
    dsimp [BpW]
    exact hBp.isPath
  have hBpW_disj_W5 : BpW.support.tail.Disjoint W5.support.tail := by
    refine arc_tail_disjoint_of_tail_C hBp ⟨cPred x, rfl⟩ hW5_Cmem ?_
    rw [hW5_mem (cPred x)]
    omega
  have hQ45p : Q45.IsPath := by
    dsimp [Q45]
    refine isPath_append_of_tail_disjoint hBpWp hW5p ?_ hBpW_disj_W5
    rw [hW5_mem (cPred b), hpos_w1, hpos_xpred]
    omega
  have hW7p : W7.IsPath := by
    dsimp [W7]
    exact cycSegWalk_isPath hc (cSucc y) a
  have hE5p : E5.IsPath := by
    dsimp [E5]
    exact hadj.isPath_toWalk
  have hE5_disj_W7 : E5.support.tail.Disjoint W7.support.tail := by
    rw [List.disjoint_left]
    intro z hzE hz7
    rw [hE5_tail, List.mem_singleton] at hzE
    subst hzE
    exact start_not_mem_tail hW7p hz7
  have hW5ep : W5e.IsPath := by
    dsimp [W5e]
    refine isPath_append_of_tail_disjoint hE5p hW7p ?_ hE5_disj_W7
    rw [hW7_mem (cSucc a), hpos_u1, hpos_yplus]
    omega
  -- lengths
  have hxy_cyc_ne : cyc x ≠ cyc y := by
    intro hEq
    have hxy : x = y := hcyc hEq
    have := congrArg (pos a) hxy
    omega
  have hB_len : 1 ≤ B.p.length := by
    have := isPath_one_le_length_of_ne B.isPath hxy_cyc_ne
    omega
  have hw1_xpred_cyc_ne : cyc (cPred b) ≠ cyc (cPred x) := by
    intro hEq
    have hux : cPred b = cPred x := hcyc hEq
    have hpos := congrArg (pos a) hux
    rw [hpos_w1, hpos_xpred] at hpos
    omega
  have hBp_len : 1 ≤ hBp.p.length := by
    have := isPath_one_le_length_of_ne hBp.isPath hw1_xpred_cyc_ne
    omega
  have hW1_len : W1.length = pos a y - pos a b := by
    dsimp [W1]
    rw [cycSegWalk_length_eq_pos_sub hc (base := a) (u := b) (v := y) (by omega)]
  have hBrev_len : BrevWalk.length = B.p.length := by
    dsimp [BrevWalk]
    rw [Walk.length_reverse]
  have hW3_len : W3.length = pos a (cPred b) - pos a x := by
    dsimp [W3]
    rw [cycSegWalk_length_eq_pos_sub hc (base := a) (u := x) (v := cPred b) hx_le_w1]
  have hW5_len : W5.length = pos a (cPred x) - 1 := by
    dsimp [W5]
    rw [Walk.length_reverse,
      cycSegWalk_length_eq_pos_sub hc (base := a) (u := cSucc a) (v := cPred x)
        huxpred_le, hpos_u1]
  have hE5_len : E5.length = 1 := by
    dsimp [E5]
  have hW7_len : W7.length = L - pos a (cSucc y) := by
    dsimp [W7]
    have hwrap : pos a a < pos a (cSucc y) := by
      rw [pos_self, hpos_yplus]
      omega
    rw [cycSegWalk_length_eq_pos_wrap hc (base := a) (u := cSucc y) (v := a) hwrap,
      pos_self]
    omega
  have hQ45_len : Q45.length = hBp.p.length + W5.length := by
    dsimp [Q45]
    rw [Walk.length_append]
  have hW5e_len : W5e.length = 1 + W7.length := by
    dsimp [W5e]
    rw [Walk.length_append, hE5_len]
  have hlen : L < W1.length + BrevWalk.length + W3.length +
      Q45.length + W5e.length + Q.p.length := by
    rw [hW1_len, hBrev_len, hW3_len, hQ45_len, hW5e_len, hW5_len, hW7_len,
      hpos_w1, hpos_xpred, hpos_yplus]
    omega
  have hlP : 1 < ((W1.append BrevWalk).append W3).length := by
    simp only [Walk.length_append]
    omega
  have hlQ : 1 < ((Q45.append W5e).append Q.p).length := by
    simp only [Walk.length_append]
    rw [hQ45_len, hW5e_len]
    omega
  -- not-in-tail facts
  have hx_not_W1 : cyc x ∉ W1.support.tail := by
    rw [hW1_mem x]
    omega
  have hb_not_W1 : cyc b ∉ W1.support.tail := by
    rw [hW1_mem b]
    omega
  have hx_not_W3 : cyc x ∉ W3.support.tail := by
    rw [hW3_mem x]
    omega
  have hb_not_W3 : cyc b ∉ W3.support.tail := by
    rw [hW3_mem b, hpos_w1]
    omega
  have hxpred_not_W1 : cyc (cPred x) ∉ W1.support.tail := by
    rw [hW1_mem (cPred x), hpos_xpred]
    omega
  have hxpred_not_W3 : cyc (cPred x) ∉ W3.support.tail := by
    rw [hW3_mem (cPred x), hpos_xpred]
    omega
  have hxpred_not_W5e : cyc (cPred x) ∉ W5e.support.tail := by
    rw [hW5e_mem (cPred x), hpos_xpred, hpos_yplus]
    omega
  have hw1_not_W5e : cyc (cPred b) ∉ W5e.support.tail := by
    rw [hW5e_mem (cPred b), hpos_w1, hpos_yplus]
    omega
  have hx_not_W5 : cyc x ∉ W5.support.tail := by
    rw [hW5_mem x]
    omega
  have hx_not_W5e : cyc x ∉ W5e.support.tail := by
    rw [hW5e_mem x, hpos_yplus]
    omega
  have hb_not_W5 : cyc b ∉ W5.support.tail := by
    rw [hW5_mem b]
    omega
  have hb_not_W5e : cyc b ∉ W5e.support.tail := by
    rw [hW5e_mem b, hpos_yplus]
    omega
  -- tail disjointness
  have hd12 : W1.support.tail.Disjoint BrevWalk.support.tail := by
    have h := arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hW1_Cmem hx_not_W1
    exact h.symm
  have hd13 : W1.support.tail.Disjoint W3.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz3
    obtain ⟨t, rfl⟩ := hW1_Cmem z hz1
    rw [hW1_mem t] at hz1
    rw [hW3_mem t] at hz3
    omega
  have hd14a : W1.support.tail.Disjoint BpW.support.tail := by
    have h := arc_tail_disjoint_of_tail_C hBp ⟨cPred x, rfl⟩ hW1_Cmem hxpred_not_W1
    exact h.symm
  have hd14b : W1.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz5
    obtain ⟨t, rfl⟩ := hW1_Cmem z hz1
    rw [hW1_mem t] at hz1
    rw [hW5_mem t] at hz5
    omega
  have hd14 : W1.support.tail.Disjoint Q45.support.tail := by
    rw [hQ45_tail, List.disjoint_append_right]
    exact ⟨hd14a, hd14b⟩
  have hd15 : W1.support.tail.Disjoint W5e.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz5e
    obtain ⟨t, rfl⟩ := hW1_Cmem z hz1
    rw [hW1_mem t] at hz1
    rw [hW5e_mem t] at hz5e
    omega
  have hd16 : W1.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hW1_Cmem hb_not_W1
    exact h.symm
  have hd23 : BrevWalk.support.tail.Disjoint W3.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hW3_Cmem hx_not_W3
  have hy_w1_ne : y ≠ cPred b := by
    intro hEq
    have hpos := congrArg (pos a) hEq
    rw [hpos_w1] at hpos
    omega
  have hd24a : BrevWalk.support.tail.Disjoint BpW.support.tail := by
    have h := arc_reverse_tail_disjoint_arc_reverse_tail_of_consec' hmax
      (i := cPred x) (u := cyc (cPred x)) (v := cyc x) (j1 := cPred b) (j2 := y)
      hBp.symm B rfl (congrArg cyc (cSucc_cPred x).symm) hy_w1_ne.symm
    have h' : BpW.support.tail.Disjoint BrevWalk.support.tail := by
      simpa [BpW, BrevWalk, Arc.symm, Walk.reverse_reverse] using h
    exact h'.symm
  have hd24b : BrevWalk.support.tail.Disjoint W5.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hW5_Cmem hx_not_W5
  have hd24 : BrevWalk.support.tail.Disjoint Q45.support.tail := by
    rw [hQ45_tail, List.disjoint_append_right]
    exact ⟨hd24a, hd24b⟩
  have hd25 : BrevWalk.support.tail.Disjoint W5e.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B ⟨x, rfl⟩ hW5e_Cmem hx_not_W5e
  have hx_b_cyc_ne : cyc x ≠ cyc b := by
    intro hEq
    have hxb : x = b := hcyc hEq
    have hpos := congrArg (pos a) hxb
    omega
  have hd26 : BrevWalk.support.tail.Disjoint Q.p.support.tail :=
    arc_reverse_tail_disjoint_HPath_tail B Q hdisj ⟨x, rfl⟩ hx_b_cyc_ne
  have hd34a : W3.support.tail.Disjoint BpW.support.tail := by
    have h := arc_tail_disjoint_of_tail_C hBp ⟨cPred x, rfl⟩ hW3_Cmem hxpred_not_W3
    exact h.symm
  have hd34b : W3.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz3 hz5
    obtain ⟨t, rfl⟩ := hW3_Cmem z hz3
    rw [hW3_mem t] at hz3
    rw [hW5_mem t] at hz5
    omega
  have hd34 : W3.support.tail.Disjoint Q45.support.tail := by
    rw [hQ45_tail, List.disjoint_append_right]
    exact ⟨hd34a, hd34b⟩
  have hd35 : W3.support.tail.Disjoint W5e.support.tail := by
    rw [List.disjoint_left]
    intro z hz3 hz5e
    obtain ⟨t, rfl⟩ := hW3_Cmem z hz3
    rw [hW3_mem t] at hz3
    rw [hW5e_mem t] at hz5e
    omega
  have hd36 : W3.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hW3_Cmem hb_not_W3
    exact h.symm
  have hd45a : BpW.support.tail.Disjoint W5e.support.tail :=
    arc_tail_disjoint_of_tail_C hBp ⟨cPred x, rfl⟩ hW5e_Cmem hxpred_not_W5e
  have hd45b : W5.support.tail.Disjoint W5e.support.tail := by
    rw [List.disjoint_left]
    intro z hz5 hz5e
    obtain ⟨t, rfl⟩ := hW5_Cmem z hz5
    rw [hW5_mem t] at hz5
    rw [hW5e_mem t] at hz5e
    omega
  have hd45 : Q45.support.tail.Disjoint W5e.support.tail := by
    rw [hQ45_tail, List.disjoint_append_left]
    exact ⟨hd45a, hd45b⟩
  have hxpred_b_cyc_ne : cyc (cPred x) ≠ cyc b := by
    intro hEq
    have hxb : cPred x = b := hcyc hEq
    have hpos := congrArg (pos a) hxb
    rw [hpos_xpred] at hpos
    omega
  have hd46a : BpW.support.tail.Disjoint Q.p.support.tail :=
    arc_tail_disjoint_HPath_tail hBp Q hdisj hxpred_b_cyc_ne
  have hd46b : W5.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hW5_Cmem hb_not_W5
    exact h.symm
  have hd46 : Q45.support.tail.Disjoint Q.p.support.tail := by
    rw [hQ45_tail, List.disjoint_append_left]
    exact ⟨hd46a, hd46b⟩
  have hd56 : W5e.support.tail.Disjoint Q.p.support.tail := by
    have h := HPath.tail_disjoint_of_tail_C Q hdisj hW5e_Cmem hb_not_W5e
    exact h.symm
  -- start conditions
  have hv02 : cyc b ∉ BrevWalk.support.tail := by
    intro hz
    have h := arc_reverse_Cmem_of_mem_tail B ⟨x, rfl⟩ hz ⟨b, rfl⟩
    have hxb : b = x := hcyc h
    have hpos := congrArg (pos a) hxb
    omega
  have hv03 : cyc b ∉ W3.support.tail := hb_not_W3
  have hv35 : cyc (cPred b) ∉ W5e.support.tail := hw1_not_W5e
  have hv36 : cyc (cPred b) ∉ Q.p.support.tail := by
    intro hz
    have h := HPath.Cmem_of_mem_tail Q hdisj hz ⟨cPred b, rfl⟩
    have hcb : cPred b = b := hcyc h
    have hpos := congrArg (pos a) hcb
    rw [hpos_w1] at hpos
    omega
  exact false_of_six_pieces hmax W1 BrevWalk W3 Q45 W5e Q.p
    hW1p B.isPath.reverse hW3p hQ45p hW5ep Q.isPath
    hv02 hv03 hv35 hv36
    hd12 hd13 hd14 hd15 hd16
    hd23 hd24 hd25 hd26
    hd34 hd35 hd36
    hd45 hd46 hd56
    hlP hlQ hlen

/-- **Bigalke–Jung Lemma 4(6), core theorem.** Let `a,b` and `c,c'` be
consecutive attachments with `c ≠ a`, let `x` be a strict interior vertex of
`L_1 = C[u_a,w_b]` and `y` a strict interior vertex of `L_i = C[u_c,w_{c'}]`.
Assuming an arc `u_a → w_b` and `AlphaLe G (|AttSet| + 1)`, there is no arc
from `cyc x` to `cyc y`. -/
theorem no_arc_inner_to_other_inner
    {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b c c' x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hcnext : IsNextAtt G cyc H c c') (hca : c ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (hx : InInner a b x) (hy : InInner c c' y)
    (B : Arc G cyc H (cyc x) (cyc y)) : False := by
  classical
  obtain ⟨j, hj, hadj⟩ :=
    exists_USucc_adj_of_inner_other hmax hconn hdisj hcnext hy halpha
  by_cases hja : j = a
  · subst j
    exact case2_eq_false hmax hconn hdisj hnext hcnext hca halpha B0 hx hy B hadj
  · by_cases hle : pos a j ≤ pos a c
    · exact case1_false hmax hconn hdisj hnext hcnext hca halpha B0 hx hy B hj hja hle hadj
    · have hgt : pos a c < pos a j := by omega
      exact case2_gt_false hmax hconn hdisj hnext hcnext hca halpha B0 hx hy B hj hgt hadj

end ProofGen.Conjecture199.BJCompLemma4_6
