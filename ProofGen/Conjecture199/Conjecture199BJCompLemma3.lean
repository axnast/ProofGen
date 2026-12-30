import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import ProofGen.Conjecture199.Conjecture199BJArc
import ProofGen.Conjecture199.Conjecture199BJArcLemma2
import ProofGen.Conjecture199.Conjecture199BJCompStruct
import ProofGen.Conjecture199.Conjecture199BJCompLemma1

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Lemma 3 (Module #45)

Component-level degree-sum bound (Bigalke–Jung Lemma 3, p. 197):
for distinct attachments `i, j` of one connected component `H` of `G - C`,

  `deg(cyc (cSucc i)) + deg(cyc (cSucc j)) <= |V| - |H|`.

The proof has two layers:
1. `false_of_common_nbr_succs`: two distinct successor vertices of attachments
   have no common neighbour outside `C ∪ H` (otherwise splice the two-edge path
   through that neighbour into the `H`-path to obtain a cycle longer than `C`).
2. `cycle_nbr_sum_bound`: the cyclic-neighbour counts satisfy
   `n(u_i, C) + n(u_j, C) <= L`, using Lemma 2 non-crossing and the explicit
   predecessor/successor injection into the non-neighbours of `u_j`.

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJCompLemma3

open SimpleGraph Classical ProofGen.Conjecture199
attribute [local instance] Classical.propDecidable
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompLemma1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two distinct successor vertices of attachment indices have no common
neighbour outside the cycle and outside `H`. -/
lemma false_of_common_nbr_succs {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i j : Fin L} (hij : i ≠ j)
    (hi : AttIdx G cyc H i) (hj : AttIdx G cyc H j)
    {x : V} (hxC : ¬ Cmem cyc x) (hxH : x ∉ H)
    (hxi : G.Adj (cyc (cSucc i)) x) (hxj : G.Adj (cyc (cSucc j)) x) : False := by
  have hL : 3 ≤ L := hmax.1.1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let base := i
  let p := pos base j
  have h0 : pos base i = 0 := pos_self base
  have hp_pos : 0 < p := by
    simpa [p, pos] using fdist_pos_of_ne hij
  have hp_ne1 : p ≠ 1 := by
    intro hp1
    have hj_eq : j = cSucc i := by
      apply pos_injective i
      rw [show pos i j = p from rfl, hp1, pos_cSucc_self hL i]
    have hcon : AttIdx G cyc H (cSucc i) := by
      simpa [hj_eq] using hj
    exact false_of_att_consec hmax hconn hdisj hi hcon
  have hp_lt : p < L := pos_lt base j
  have hp_le : p ≤ L - 2 := by
    by_contra hnot
    have hpL1 : p = L - 1 := by omega
    have hcsj : cSucc j = base := by
      by_contra hne
      have hpos := pos_cSucc_of_ne (base := base) (a := j) hne
      have hlt := pos_lt base (cSucc j)
      omega
    have hcon : AttIdx G cyc H (cSucc j) := by
      simpa [hcsj] using hi
    exact false_of_att_consec hmax hconn hdisj hj hcon
  have hp_ge2 : 2 ≤ p := by omega
  have hcsj_ne_base : cSucc j ≠ base := by
    intro hEq
    have hpL := pos_eq_pred_of_cSucc_eq_base hL (base := base) (a := j) hEq
    omega
  have hpos_csj : pos base (cSucc j) = p + 1 := by
    have := pos_cSucc_of_ne (base := base) (a := j) hcsj_ne_base
    exact this
  have hpos_ui : pos base (cSucc i) = 1 := pos_cSucc_self hL i
  have hle : pos base (cSucc i) ≤ pos base j := by
    rw [hpos_ui]
    exact hp_pos
  have hwrap : pos base i < pos base (cSucc j) := by
    rw [hpos_csj]
    omega
  obtain ⟨HP, z, hz_sup, hz_na1, hz_na2, hz_H⟩ :=
    exists_HPath hcyc hconn hdisj hi hj hij
  let q1 : G.Walk (cyc (cSucc j)) (cyc i) := cycSegWalk hc (cSucc j) i
  let q3 : G.Walk (cyc j) (cyc (cSucc i)) := (cycSegWalk hc (cSucc i) j).reverse
  let q : G.Walk (cyc (cSucc j)) (cyc (cSucc i)) := (q1.append HP.p).append q3
  have hq1p : q1.IsPath := cycSegWalk_isPath hc (cSucc j) i
  have hq3p : q3.IsPath := (cycSegWalk_isPath hc (cSucc i) j).reverse
  have hCq1 : ∀ t ∈ q1.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_tail_mem_Cmem hc (cSucc j) i ht
  have hCq3 : ∀ t ∈ q3.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_reverse_tail_mem_Cmem hc (cSucc i) j ht
  have hq1j : cyc j ∉ q1.support.tail := by
    intro hm
    have h := (mem_cycSegWalk_tail_pos_of_gt hc hwrap).mp hm
    rw [hpos_csj] at h
    omega
  have hHj_not : cyc (cSucc j) ∉ HP.p.support.tail := by
    intro hm
    have hEq := HP.Cmem_of_mem_tail hdisj hm ⟨cSucc j, rfl⟩
    exact cSucc_ne_self hL j (hcyc hEq)
  have hq3_start_not : cyc (cSucc j) ∉ q3.support.tail := by
    intro hm
    have hm' : cyc (cSucc j) ∈ (cycSegWalk hc (cSucc i) j).reverse.support.tail := hm
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc hle).mp hm'
    rw [hpos_csj, hpos_ui] at h
    omega
  have hd1H : q1.support.tail.Disjoint HP.p.support.tail := by
    rw [List.disjoint_comm]
    exact HPath.tail_disjoint_of_tail_C HP hdisj hCq1 hq1j
  have hd13 : q1.support.tail.Disjoint q3.support.tail := by
    rw [List.disjoint_left]
    intro w hw1 hw3
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc (cSucc j) i hw1
    have h1 := (mem_cycSegWalk_tail_pos_of_gt hc hwrap).mp hw1
    have hw3' : cyc t ∈ (cycSegWalk hc (cSucc i) j).reverse.support.tail := hw3
    have h3 := (mem_cycSegWalk_reverse_tail_pos_of_le hc hle).mp hw3'
    rw [hpos_csj] at h1
    rw [hpos_ui] at h3
    omega
  have hdH3 : HP.p.support.tail.Disjoint q3.support.tail :=
    HPath.tail_disjoint_of_tail_C HP hdisj hCq3 (start_not_mem_tail hq3p)
  have hqPath : q.IsPath := by
    change ((q1.append HP.p).append q3).IsPath
    exact isPath_append3 q1 HP.p q3 hq1p HP.isPath hq3p
      hHj_not hq3_start_not hd1H hd13 hdH3
  have hHPlen : 2 ≤ HP.p.length := HPath.length_ge_two HP hz_sup hz_na1 hz_na2
  have hq1len : q1.length = L - (p + 1) := by
    change (cycSegWalk hc (cSucc j) i).length = _
    rw [cycSegWalk_length_eq_pos_wrap hc hwrap, hpos_csj, h0, Nat.add_zero]
  have hq3len : q3.length = p - 1 := by
    change (cycSegWalk hc (cSucc i) j).reverse.length = _
    rw [Walk.length_reverse, cycSegWalk_length_eq_pos_sub hc hle, hpos_ui]
  have hqlen : L ≤ q.length := by
    change L ≤ ((q1.append HP.p).append q3).length
    rw [Walk.length_append, Walk.length_append, hq1len, hq3len]
    omega
  let Pwalk : G.Walk (cyc (cSucc i)) (cyc (cSucc j)) :=
    (Walk.cons hxi Walk.nil).concat hxj.symm
  have hui_uj : cyc (cSucc i) ≠ cyc (cSucc j) := by
    intro hEq
    exact hij (cSucc_injective (hcyc hEq))
  have hPpath : Pwalk.IsPath := by
    rw [Walk.isPath_def]
    simp [Pwalk, Walk.support_cons, Walk.support_concat,
      hxi.ne, hxj.ne.symm, hui_uj]
  have hPlen : Pwalk.length = 2 := by
    simp [Pwalk]
  have hPtail : ∀ w, w ∈ Pwalk.support.tail →
      w = x ∨ w = cyc (cSucc j) := by
    intro w hw
    simp [Pwalk, Walk.support_cons, Walk.support_concat] at hw
    exact hw
  have hx_not_q : x ∉ q.support.tail := by
    intro hxq
    change x ∈ ((q1.append HP.p).append q3).support.tail at hxq
    rw [support_tail_append_walk (q1.append HP.p) q3,
      support_tail_append_walk q1 HP.p] at hxq
    simp only [List.mem_append] at hxq
    rcases hxq with (hx1 | hxHmem) | hx3
    · exact hxC (hCq1 x hx1)
    · by_cases hC : Cmem cyc x
      · exact hxC hC
      · exact hxH (HP.mem_H_of_mem_tail hxHmem hC)
    · exact hxC (hCq3 x hx3)
  have hdisjPq : Pwalk.support.tail.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro w hwP hwq
    rcases hPtail w hwP with rfl | rfl
    · exact hx_not_q hwq
    · exact start_not_mem_tail hqPath hwq
  exact false_of_two_paths' hmax hPpath hqPath hdisjPq
    (by omega) (by omega) (by omega)

/-- Cyclic predecessor is injective on `Fin L`. -/
lemma cPred_injective {L : ℕ} : Function.Injective (@cPred L) := by
  intro a b h
  have h' := congrArg cSucc h
  simpa [cSucc_cPred] using h'

/-- Rotating an open cyclic arc: `a, c, b` implies `b, a, c`. -/
lemma onOpen_rotate {L : ℕ} {a b c : Fin L} (h : OnOpen a b c) :
    OnOpen b c a := by
  have hx : 0 < fdist a c := h.1
  have hy : fdist a c < fdist a b := h.2
  have hb : fdist a b < L := fdist_lt a b
  have hba : fdist b a = L - fdist a b := by
    have hcond : pos a a < pos a b := by
      rw [pos_self]; exact lt_trans hx hy
    have h' := fdist_eq_wrap_of_pos_gt a b a hcond
    rw [pos_self, Nat.add_zero] at h'
    exact h'
  have hbc : fdist b c = L - fdist a b + fdist a c := by
    have h' := fdist_eq_wrap_of_pos_gt a b c (by simpa [pos] using hy)
    simpa [pos] using h'
  refine ⟨?_, ?_⟩
  · rw [hba]; omega
  · rw [hba, hbc]; omega

/-- Second rotation of an open cyclic arc: `a, c, b` implies `c, a, b`. -/
lemma onOpen_rotate2 {L : ℕ} {a b c : Fin L} (h : OnOpen a b c) :
    OnOpen c a b := by
  have hx : 0 < fdist a c := h.1
  have hy : fdist a c < fdist a b := h.2
  have hb : fdist a b < L := fdist_lt a b
  have hcb : fdist c b = fdist a b - fdist a c := by
    have h' := fdist_eq_sub_of_pos_le a c b (le_of_lt (by simpa [pos] using hy))
    simpa [pos] using h'
  have hca : fdist c a = L - fdist a c := by
    have hcond : pos a a < pos a c := by
      rw [pos_self]; exact hx
    have h' := fdist_eq_wrap_of_pos_gt a c a hcond
    rw [pos_self, Nat.add_zero] at h'
    exact h'
  refine ⟨?_, ?_⟩
  · rw [hcb]; omega
  · rw [hcb, hca]; omega

/-- The reverse open arc with the same middle point is impossible. -/
lemma not_onOpen_swap_ends {L : ℕ} {a b c : Fin L} (h : OnOpen a b c) :
    ¬ OnOpen c b a := by
  intro g
  have hx : 0 < fdist a c := h.1
  have hy : fdist a c < fdist a b := h.2
  have hb : fdist a b < L := fdist_lt a b
  have hca : fdist c a = L - fdist a c := by
    have hcond : pos a a < pos a c := by
      rw [pos_self]; exact hx
    have h' := fdist_eq_wrap_of_pos_gt a c a hcond
    rw [pos_self, Nat.add_zero] at h'
    exact h'
  have hcb : fdist c b = fdist a b - fdist a c := by
    have h' := fdist_eq_sub_of_pos_le a c b (le_of_lt (by simpa [pos] using hy))
    simpa [pos] using h'
  have hlt : fdist c a < fdist c b := g.2
  rw [hca, hcb] at hlt
  omega

/-- If `t` lies strictly after `v` on the forward cycle from `v` to `u`, then
`t` also lies after `v` relative to base `u`. -/
lemma pos_gt_of_onOpen_right {L : ℕ} {u v t : Fin L}
    (h : OnOpen v u t) : pos u v < pos u t := by
  have hpos_vt : 0 < fdist v t := h.1
  have hlt : fdist v t < fdist v u := h.2
  have hne_vu : v ≠ u := by
    intro he
    rw [he, fdist_eq_zero_iff.mpr rfl] at hlt
    omega
  have hne_uv : u ≠ v := hne_vu.symm
  have huv_pos : 0 < pos u v := by
    simpa [pos] using fdist_pos_of_ne hne_uv
  have hne_pos : pos u t ≠ pos u v := by
    intro he
    have htv : t = v := pos_injective u he
    subst t
    rw [fdist_eq_zero_iff.mpr rfl] at hpos_vt
    omega
  rcases lt_or_gt_of_ne hne_pos with hlt_tv | hgt
  · exfalso
    have hvu : fdist v u = L - pos u v := by
      have h' := fdist_eq_wrap_of_pos_gt u v u (by rw [pos_self]; exact huv_pos)
      rw [pos_self, Nat.add_zero] at h'
      exact h'
    have hvt : fdist v t = L - pos u v + pos u t := by
      have h' := fdist_eq_wrap_of_pos_gt u v t (by simpa [pos] using hlt_tv)
      simpa [pos] using h'
    rw [hvu, hvt] at hlt
    omega
  · exact hgt

/-- If `t` lies in `C(u_i, u_j)` and `u_i ~ t`, then the predecessor of `t`
is not adjacent to `u_j`. -/
lemma pred_not_adj_of_onOpen_left {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i j : Fin L} (hij : i ≠ j)
    (hi : AttIdx G cyc H i) (hj : AttIdx G cyc H j)
    {t : Fin L} (hon : OnOpen (cSucc i) (cSucc j) t)
    (hadj : G.Adj (cyc (cSucc i)) (cyc t)) :
    ¬ G.Adj (cyc (cSucc j)) (cyc (cPred t)) := by
  intro hbad
  have hL : 3 ≤ L := hmax.1.1
  have huv : cSucc i ≠ cSucc j := fun h => hij (cSucc_injective h)
  have hnoedge : ¬ G.Adj (cyc (cSucc i)) (cyc (cSucc j)) :=
    no_edge_between_succs_of_component hmax hconn hdisj hij hi hj
  have htu : t ≠ cSucc i := by
    intro h
    have hpos := hon.1
    rw [h, fdist_eq_zero_iff.mpr rfl] at hpos
    omega
  have htv : t ≠ cSucc j := by
    intro h
    have hlt := hon.2
    rw [h] at hlt
    exact lt_irrefl _ hlt
  have h_i1j1 : cSucc j ≠ cPred t := by
    intro h
    have hcsv_t : cSucc (cSucc j) = t := by
      calc cSucc (cSucc j) = cSucc (cPred t) := by rw [h]
        _ = t := cSucc_cPred t
    have hne : cSucc (cSucc j) ≠ cSucc i := by
      intro he
      exact htu (by rw [← hcsv_t, he])
    have hpos_cs := pos_cSucc_of_ne (base := cSucc i) (a := cSucc j) hne
    have hlt : pos (cSucc i) (cSucc (cSucc j)) < pos (cSucc i) (cSucc j) := by
      rw [hcsv_t]
      exact hon.2
    rw [hpos_cs] at hlt
    omega
  have h_i1j2 : cSucc i ≠ cPred t := by
    intro h
    apply hnoedge
    rw [← h] at hbad
    exact hbad.symm
  have h_j1i2 : cSucc j ≠ t := htv.symm
  have h_j2i2 : cSucc i ≠ t := htu.symm
  have h_j12 : cSucc j ≠ cSucc i := huv.symm
  have hconcl : OnOpen t (cSucc j) (cSucc i) :=
    lemma2_UU hmax hconn hdisj (i1 := cPred t) (i2 := t)
      (j1 := cSucc j) (j2 := cSucc i)
      (cSucc_cPred t).symm
      ⟨j, hj, rfl⟩ ⟨i, hi, rfl⟩
      (by simpa using h_i1j1) (by simpa using h_j1i2)
      (by simpa using h_i1j2) (by simpa using h_j2i2) (by simpa using h_j12)
      (Arc.of_adj hbad.symm) (Arc.of_adj hadj.symm)
  exact (not_onOpen_swap_ends hon) hconcl

/-- If `t` lies in `C(u_j, u_i)` and `u_i ~ t`, then the successor of `t`
is not adjacent to `u_j`. -/
lemma succ_not_adj_of_onOpen_right {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i j : Fin L} (hij : i ≠ j)
    (hi : AttIdx G cyc H i) (hj : AttIdx G cyc H j)
    {t : Fin L} (hon : OnOpen (cSucc j) (cSucc i) t)
    (hadj : G.Adj (cyc (cSucc i)) (cyc t)) :
    ¬ G.Adj (cyc (cSucc j)) (cyc (cSucc t)) := by
  intro hbad
  have hnoedge : ¬ G.Adj (cyc (cSucc i)) (cyc (cSucc j)) :=
    no_edge_between_succs_of_component hmax hconn hdisj hij hi hj
  have huv : cSucc i ≠ cSucc j := fun h => hij (cSucc_injective h)
  have htu : t ≠ cSucc i := by
    intro h
    have hlt := hon.2
    rw [h] at hlt
    exact lt_irrefl _ hlt
  have htv : t ≠ cSucc j := by
    intro h
    have hpos := hon.1
    rw [h, fdist_eq_zero_iff.mpr rfl] at hpos
    omega
  have hcs_ne_u : cSucc t ≠ cSucc i := by
    intro h
    apply hnoedge
    rw [h] at hbad
    exact hbad.symm
  have hcs_ne_v : cSucc t ≠ cSucc j := by
    intro h
    exact hbad.ne (by rw [h])
  -- Position contradiction for the non-boundary case.
  have hpos_cs : pos (cSucc j) (cSucc t) = pos (cSucc j) t + 1 :=
    pos_cSucc_of_ne (base := cSucc j) (a := t) hcs_ne_v
  have hle_succ_u : pos (cSucc j) (cSucc t) ≤ pos (cSucc j) (cSucc i) := by
    rw [hpos_cs]
    have hlt' : pos (cSucc j) t < pos (cSucc j) (cSucc i) := hon.2
    omega
  have hlt_succ_u : pos (cSucc j) (cSucc t) < pos (cSucc j) (cSucc i) := by
    refine lt_of_le_of_ne hle_succ_u ?_
    intro heq
    exact hcs_ne_u (pos_injective (cSucc j) heq)
  have hpos_cs_pos : 0 < pos (cSucc j) (cSucc t) := by
    rw [hpos_cs]
    have hpos_t : 0 < pos (cSucc j) t := hon.1
    omega
  have hfd_v : fdist (cSucc t) (cSucc j) = L - pos (cSucc j) (cSucc t) := by
    have hcond : pos (cSucc j) (cSucc j) < pos (cSucc j) (cSucc t) := by
      rw [pos_self]; exact hpos_cs_pos
    have h' := fdist_eq_wrap_of_pos_gt (cSucc j) (cSucc t) (cSucc j) hcond
    simpa [pos_self] using h'
  have hfd_u : fdist (cSucc t) (cSucc i) =
      pos (cSucc j) (cSucc i) - pos (cSucc j) (cSucc t) := by
    have h' := fdist_eq_sub_of_pos_le (cSucc j) (cSucc t) (cSucc i)
      (le_of_lt (by simpa [pos] using hlt_succ_u))
    simpa [pos] using h'
  have hconcl : OnOpen (cSucc t) (cSucc i) (cSucc j) :=
    lemma2_UU hmax hconn hdisj (i1 := t) (i2 := cSucc t)
      (j1 := cSucc i) (j2 := cSucc j) rfl
      ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
      (by simpa using htu.symm) (by simpa using hcs_ne_u.symm)
      (by simpa using htv.symm) (by simpa using hcs_ne_v.symm) (by simpa using huv)
      (Arc.of_adj hadj.symm) (Arc.of_adj hbad.symm)
  have hcontra : fdist (cSucc t) (cSucc j) < fdist (cSucc t) (cSucc i) :=
    hconcl.2
  rw [hfd_v, hfd_u] at hcontra
  have hpos_u_lt : pos (cSucc j) (cSucc i) < L := pos_lt (cSucc j) (cSucc i)
  omega

/-- Cycle-neighbour count bound: the numbers of neighbours of two distinct
successor vertices on the cycle sum to at most `L`. -/
lemma cyclic_neighbor_count_le {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i j : Fin L} (hij : i ≠ j)
    (hi : AttIdx G cyc H i) (hj : AttIdx G cyc H j) :
    (Finset.univ.filter (fun t : Fin L => G.Adj (cyc (cSucc i)) (cyc t))).card
      + (Finset.univ.filter
          (fun t : Fin L => G.Adj (cyc (cSucc j)) (cyc t))).card ≤ L := by
  classical
  let u : Fin L := cSucc i
  let v : Fin L := cSucc j
  have hL : 3 ≤ L := hmax.1.1
  have huv : u ≠ v := by
    intro h
    exact hij (cSucc_injective h)
  have hnoedge : ¬ G.Adj (cyc u) (cyc v) :=
    no_edge_between_succs_of_component hmax hconn hdisj hij hi hj
  let Ai : Finset (Fin L) := Finset.univ.filter (fun t => G.Adj (cyc u) (cyc t))
  let Aj : Finset (Fin L) := Finset.univ.filter (fun t => G.Adj (cyc v) (cyc t))
  let Abarj : Finset (Fin L) :=
    Finset.univ.filter (fun t => t ≠ v ∧ ¬ G.Adj (cyc v) (cyc t))
  let t1 : Fin L := cSucc u
  let D : Finset (Fin L) := Ai.erase t1
  let φ : Fin L → Fin L := fun t => if OnOpen u v t then cPred t else cSucc t
  have hφ_maps : ∀ t ∈ D, φ t ∈ Abarj := by
    intro t htD
    have hne_t1 : t ≠ t1 := (Finset.mem_erase.mp htD).1
    have htAi : t ∈ Ai := (Finset.mem_erase.mp htD).2
    have hadj : G.Adj (cyc u) (cyc t) := (Finset.mem_filter.mp htAi).2
    have htu : t ≠ u := by
      intro h
      subst t
      exact hadj.ne rfl
    have htv : t ≠ v := by
      intro h
      subst t
      exact hnoedge hadj
    have hor := onOpen_or_of_ne (i2 := u) (j1 := v) (j2 := t)
      huv htu.symm htv.symm
    by_cases harc1 : OnOpen u v t
    · have hpred_nonadj : ¬ G.Adj (cyc v) (cyc (cPred t)) :=
        pred_not_adj_of_onOpen_left hmax hconn hdisj hij hi hj harc1 hadj
      have hpred_ne_v : cPred t ≠ v := by
        intro heq
        have hcs_eq : t = cSucc v := by
          calc t = cSucc (cPred t) := (cSucc_cPred t).symm
            _ = cSucc v := by rw [heq]
        have hcs_ne_u : cSucc v ≠ u := by
          intro he
          exact htu (by rw [hcs_eq, he])
        have hpos_cs := pos_cSucc_of_ne (base := u) (a := v) hcs_ne_u
        have hlt : pos u t < pos u v := harc1.2
        rw [hcs_eq, hpos_cs] at hlt
        omega
      have hφeq : φ t = cPred t := by simp [φ, harc1]
      rw [hφeq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hpred_ne_v, hpred_nonadj⟩⟩
    · have hrot : OnOpen u t v := hor.resolve_left harc1
      have harc2 : OnOpen v u t := onOpen_rotate2 hrot
      have hsucc_nonadj : ¬ G.Adj (cyc v) (cyc (cSucc t)) :=
        succ_not_adj_of_onOpen_right hmax hconn hdisj hij hi hj harc2 hadj
      have hsucc_ne_v : cSucc t ≠ v := by
        intro heq
        have ht_pred : t = cPred v := by
          apply cSucc_injective
          rw [cSucc_cPred, heq]
        have hgt := pos_gt_of_onOpen_right harc2
        have hpc := pos_cPred_of_ne (base := u) (a := v) huv
        rw [ht_pred, hpc] at hgt
        omega
      have hφeq : φ t = cSucc t := by simp [φ, harc1]
      rw [hφeq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hsucc_ne_v, hsucc_nonadj⟩⟩
  have hφ_inj : (D : Set (Fin L)).InjOn φ := by
    intro a ha b hb heq
    have hane : a ≠ t1 := (Finset.mem_erase.mp ha).1
    have hbne : b ≠ t1 := (Finset.mem_erase.mp hb).1
    have haAi : a ∈ Ai := (Finset.mem_erase.mp ha).2
    have hbAi : b ∈ Ai := (Finset.mem_erase.mp hb).2
    have hadj_a : G.Adj (cyc u) (cyc a) := (Finset.mem_filter.mp haAi).2
    have hadj_b : G.Adj (cyc u) (cyc b) := (Finset.mem_filter.mp hbAi).2
    have hau : a ≠ u := by
      intro h; subst a; exact hadj_a.ne rfl
    have hbu : b ≠ u := by
      intro h; subst b; exact hadj_b.ne rfl
    have hav : a ≠ v := by
      intro h; subst a; exact hnoedge hadj_a
    have hbv : b ≠ v := by
      intro h; subst b; exact hnoedge hadj_b
    have ha_cases : OnOpen u v a ∨ OnOpen v u a := by
      rcases onOpen_or_of_ne (i2 := u) (j1 := v) (j2 := a)
        huv hau.symm hav.symm with h | h
      · exact Or.inl h
      · exact Or.inr (onOpen_rotate2 h)
    have hb_cases : OnOpen u v b ∨ OnOpen v u b := by
      rcases onOpen_or_of_ne (i2 := u) (j1 := v) (j2 := b)
        huv hbu.symm hbv.symm with h | h
      · exact Or.inl h
      · exact Or.inr (onOpen_rotate2 h)
    by_cases harca : OnOpen u v a
    · by_cases harcb : OnOpen u v b
      · have hφa : φ a = cPred a := by simp [φ, harca]
        have hφb : φ b = cPred b := by simp [φ, harcb]
        rw [hφa, hφb] at heq
        exact cPred_injective heq
      · have harcb2 : OnOpen v u b := hb_cases.resolve_left harcb
        have hpred_pos : pos u (cPred a) = pos u a - 1 :=
          pos_cPred_of_ne (base := u) (a := a) hau.symm
        have ha_pos_gt0 : 0 < pos u a := harca.1
        have ha_pos_lt_d : pos u a < pos u v := harca.2
        have ha_pos_ne1 : pos u a ≠ 1 := by
          intro hp1
          apply hane
          apply pos_injective u
          calc pos u a = 1 := hp1
            _ = pos u (cSucc u) := (pos_cSucc_self hL u).symm
        have ha_pos_ge2 : 2 ≤ pos u a := by
          rcases lt_or_gt_of_ne ha_pos_ne1 with hlt1 | hgt1
          · omega
          · exact hgt1
        have hb_pos_gt : pos u v < pos u b := pos_gt_of_onOpen_right harcb2
        have hφa : φ a = cPred a := by simp [φ, harca]
        have hφb : φ b = cSucc b := by simp [φ, harcb]
        rw [hφa, hφb] at heq
        have heqpos := congrArg (pos u) heq
        rw [hpred_pos] at heqpos
        by_cases hbcs : cSucc b = u
        · rw [hbcs, pos_self] at heqpos
          omega
        · have hpos_sb : pos u (cSucc b) = pos u b + 1 :=
            pos_cSucc_of_ne (base := u) (a := b) hbcs
          rw [hpos_sb] at heqpos
          omega
    · by_cases harcb : OnOpen u v b
      · have harca2 : OnOpen v u a := ha_cases.resolve_left harca
        have hpred_pos : pos u (cPred b) = pos u b - 1 :=
          pos_cPred_of_ne (base := u) (a := b) hbu.symm
        have hb_pos_gt0 : 0 < pos u b := harcb.1
        have hb_pos_lt_d : pos u b < pos u v := harcb.2
        have hb_pos_ne1 : pos u b ≠ 1 := by
          intro hp1
          apply hbne
          apply pos_injective u
          calc pos u b = 1 := hp1
            _ = pos u (cSucc u) := (pos_cSucc_self hL u).symm
        have hb_pos_ge2 : 2 ≤ pos u b := by
          rcases lt_or_gt_of_ne hb_pos_ne1 with hlt1 | hgt1
          · omega
          · exact hgt1
        have ha_pos_gt : pos u v < pos u a := pos_gt_of_onOpen_right harca2
        have hφa : φ a = cSucc a := by simp [φ, harca]
        have hφb : φ b = cPred b := by simp [φ, harcb]
        rw [hφa, hφb] at heq
        have heqpos := congrArg (pos u) heq.symm
        rw [hpred_pos] at heqpos
        by_cases hacs : cSucc a = u
        · rw [hacs, pos_self] at heqpos
          omega
        · have hpos_sa : pos u (cSucc a) = pos u a + 1 :=
            pos_cSucc_of_ne (base := u) (a := a) hacs
          rw [hpos_sa] at heqpos
          omega
      · have harca2 : OnOpen v u a := ha_cases.resolve_left harca
        have harcb2 : OnOpen v u b := hb_cases.resolve_left harcb
        have hφa : φ a = cSucc a := by simp [φ, harca]
        have hφb : φ b = cSucc b := by simp [φ, harcb]
        rw [hφa, hφb] at heq
        exact cSucc_injective heq
  have hD_le_bar : D.card ≤ Abarj.card :=
    Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  have hAi_le_D1 : Ai.card ≤ D.card + 1 := by
    by_cases hm : t1 ∈ Ai
    · have hDc : D.card = Ai.card - 1 := by
        dsimp [D]
        rw [Finset.card_erase_of_mem hm]
      omega
    · have hDc : D.card = Ai.card := by
        dsimp [D]
        rw [Finset.erase_eq_of_notMem hm]
      omega
  have hAi_le_bar1 : Ai.card ≤ Abarj.card + 1 := by omega
  have hdisj_part : Disjoint Aj Abarj := by
    rw [Finset.disjoint_left]
    intro t htAj htAbar
    have hadj := (Finset.mem_filter.mp htAj).2
    have hna := (Finset.mem_filter.mp htAbar).2.2
    exact hna hadj
  have hunion : Aj ∪ Abarj = Finset.univ.erase v := by
    ext t
    constructor
    · intro ht
      rcases Finset.mem_union.mp ht with h | h
      · have hadj := (Finset.mem_filter.mp h).2
        have htv : t ≠ v := by
          intro he
          subst t
          exact hadj.ne rfl
        exact Finset.mem_erase.mpr ⟨htv, Finset.mem_univ t⟩
      · have htv := (Finset.mem_filter.mp h).2.1
        exact Finset.mem_erase.mpr ⟨htv, Finset.mem_univ t⟩
    · intro ht
      have htv := (Finset.mem_erase.mp ht).1
      by_cases hadj : G.Adj (cyc v) (cyc t)
      · exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩))
      · exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htv, hadj⟩))
  have herase : (Finset.univ.erase v).card = L - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  have hcard_part : Aj.card + Abarj.card = L - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_part, hunion, herase]
  change Ai.card + Aj.card ≤ L
  omega

/-- The cycle neighbours of a vertex correspond to the indices whose cycle
images are adjacent to it. -/
lemma card_neighbors_inter_cycle {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hcyc : Function.Injective cyc) (x : V) :
    (G.neighborFinset x ∩ Finset.univ.image cyc).card =
      (Finset.univ.filter (fun t : Fin L => G.Adj x (cyc t))).card := by
  classical
  let C : Finset V := Finset.univ.image cyc
  let Ai : Finset (Fin L) := Finset.univ.filter (fun t : Fin L => G.Adj x (cyc t))
  have himg : Ai.image cyc = G.neighborFinset x ∩ C := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      have hadj : G.Adj x (cyc t) := (Finset.mem_filter.mp ht).2
      exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset x (cyc t)).mpr hadj,
          Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
    · intro hy
      rcases Finset.mem_inter.mp hy with ⟨hN, hC⟩
      rcases Finset.mem_image.mp hC with ⟨t, _, rfl⟩
      have hadj : G.Adj x (cyc t) := (G.mem_neighborFinset x (cyc t)).mp hN
      exact Finset.mem_image.mpr
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ hcyc] at hcard
  exact hcard.symm

/-- **Bigalke–Jung Lemma 3 (component form).** For distinct attachment indices
`i ≠ j` of one connected component `H` of `G - C`, the successor vertices
`cyc (cSucc i)` and `cyc (cSucc j)` satisfy

  `d(cyc (cSucc i)) + d(cyc (cSucc j)) ≤ |V| - |H|`.
-/
theorem lemma3_degree_sum {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i j : Fin L} (hij : i ≠ j)
    (hi : AttIdx G cyc H i) (hj : AttIdx G cyc H j) :
    G.degree (cyc (cSucc i)) + G.degree (cyc (cSucc j)) ≤
      Fintype.card V - H.card := by
  classical
  let u : Fin L := cSucc i
  let v : Fin L := cSucc j
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let C : Finset V := Finset.univ.image cyc
  have hCcard : C.card = L := by
    dsimp [C]
    rw [Finset.card_image_of_injective _ hcyc]
    simp
  let Ai : Finset (Fin L) := Finset.univ.filter (fun t => G.Adj (cyc u) (cyc t))
  let Aj : Finset (Fin L) := Finset.univ.filter (fun t => G.Adj (cyc v) (cyc t))
  have hcyc_sum : Ai.card + Aj.card ≤ L := by
    simpa [Ai, Aj, u, v] using
      cyclic_neighbor_count_le hmax hconn hdisj hij hi hj
  have hAi_card : (G.neighborFinset (cyc u) ∩ C).card = Ai.card := by
    simpa [Ai, C, u] using
      card_neighbors_inter_cycle (G := G) (cyc := cyc) hcyc (cyc u)
  have hAj_card : (G.neighborFinset (cyc v) ∩ C).card = Aj.card := by
    simpa [Aj, C, v] using
      card_neighbors_inter_cycle (G := G) (cyc := cyc) hcyc (cyc v)
  let Bi : Finset V := G.neighborFinset (cyc u) \ C
  let Bj : Finset V := G.neighborFinset (cyc v) \ C
  have hBi_Bj : Disjoint Bi Bj := by
    rw [Finset.disjoint_left]
    intro x hxBi hxBj
    have hxNi : x ∈ G.neighborFinset (cyc u) := (Finset.mem_sdiff.mp hxBi).1
    have hxNj : x ∈ G.neighborFinset (cyc v) := (Finset.mem_sdiff.mp hxBj).1
    have hxC : x ∉ C := (Finset.mem_sdiff.mp hxBi).2
    have hxi : G.Adj (cyc u) x := (G.mem_neighborFinset (cyc u) x).mp hxNi
    have hxj : G.Adj (cyc v) x := (G.mem_neighborFinset (cyc v) x).mp hxNj
    have hxnotC : ¬ Cmem cyc x := by
      intro hmem
      rcases hmem with ⟨t, ht⟩
      exact hxC (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
    have hxnotH : x ∉ H := by
      intro hxH
      exact att_no_adj_succ hmax hconn hdisj hi hxH hxi.symm
    exact false_of_common_nbr_succs hmax hconn hdisj hij hi hj
      hxnotC hxnotH hxi hxj
  have hBi_sub : Bi ⊆ (Finset.univ \ H) \ C := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxC⟩
    have hxi : G.Adj (cyc u) x := (G.mem_neighborFinset (cyc u) x).mp hxN
    have hxH : x ∉ H := fun hxH =>
      att_no_adj_succ hmax hconn hdisj hi hxH hxi.symm
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxH⟩, hxC⟩
  have hBj_sub : Bj ⊆ (Finset.univ \ H) \ C := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxC⟩
    have hxj : G.Adj (cyc v) x := (G.mem_neighborFinset (cyc v) x).mp hxN
    have hxH : x ∉ H := fun hxH =>
      att_no_adj_succ hmax hconn hdisj hj hxH hxj.symm
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxH⟩, hxC⟩
  have hoff : Bi.card + Bj.card ≤ ((Finset.univ \ H) \ C).card := by
    rw [← Finset.card_union_of_disjoint hBi_Bj]
    exact Finset.card_le_card (Finset.union_subset hBi_sub hBj_sub)
  have hCsub : C ⊆ Finset.univ \ H := by
    intro x hx
    have hxnotH : x ∉ H := by
      intro hxH
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact hdisj (cyc t) hxH t rfl
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnotH⟩
  have hcard1 : ((Finset.univ \ H) \ C).card + C.card =
      (Finset.univ \ H).card :=
    Finset.card_sdiff_add_card_eq_card hCsub
  have hcard2 : (Finset.univ \ H).card + H.card =
      (Finset.univ : Finset V).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
  have hcardUniv : (Finset.univ : Finset V).card = Fintype.card V :=
    Finset.card_univ
  have hdeg_u : G.degree (cyc u) =
      Bi.card + (G.neighborFinset (cyc u) ∩ C).card := by
    rw [← G.card_neighborFinset_eq_degree (cyc u)]
    dsimp [Bi]
    exact (Finset.card_sdiff_add_card_inter (G.neighborFinset (cyc u)) C).symm
  have hdeg_v : G.degree (cyc v) =
      Bj.card + (G.neighborFinset (cyc v) ∩ C).card := by
    rw [← G.card_neighborFinset_eq_degree (cyc v)]
    dsimp [Bj]
    exact (Finset.card_sdiff_add_card_inter (G.neighborFinset (cyc v)) C).symm
  have hdeg_u' : G.degree (cyc u) = Bi.card + Ai.card := by
    rw [hdeg_u, hAi_card]
  have hdeg_v' : G.degree (cyc v) = Bj.card + Aj.card := by
    rw [hdeg_v, hAj_card]
  have htot : G.degree (cyc u) + G.degree (cyc v) =
      (Bi.card + Ai.card) + (Bj.card + Aj.card) := by
    rw [hdeg_u', hdeg_v']
  change G.degree (cyc u) + G.degree (cyc v) ≤ Fintype.card V - H.card
  omega

end ProofGen.Conjecture199.BJCompLemma3
