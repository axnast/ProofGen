import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJCompLemma4
import ProofGen.Conjecture199.Conjecture199BJCompLemma4_6
import ProofGen.Conjecture199.Conjecture199BJCompCycleKit
import ProofGen.Conjecture199.Conjecture199BJCompLemma6

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Lemma 5

Component-level, arc-faithful formalization of clauses (7), (8), (9) of
Bigalke–Jung (1979) Lemma 5.

For a longest cycle `cyc : Fin L → V`, a connected off-cycle component `H`,
consecutive attachments `a,b` (first segment `L_1 = C[u_1,w_1]`, with
`u_1 = cyc (cSucc a)` and `w_1 = cyc (cPred b)`), and `AlphaLe G (|AttSet|+1)`,
we formalize:

* **(7)** for `2 ≤ j < i`, given arcs from `u_1` to `w_1` and from `u_i` to
  `w_j = cyc (cPred jn)` (`jn` the next attachment after `j`), there is no arc
  from `C[u_1,w_1]` to `{v_{j+1}, v_i}`;
* **(8)** for `i = 1 < j`, given arcs from `u_1` to `w_1` and from `u_1` to `w_j`,
  there is no arc from `C(u_1,w_1]` to `{v_{j+1}, v_1}`;
* **(9)** for `i > j = 1`, given arcs from `u_1` to `w_1` and from `u_i` to `w_1`,
  there is no arc from `C[u_1,w_1)` to `{v_2, v_i}`.

The proof follows the paper: any forbidden arc, combined with the two given
arcs and Lemma 4, yields a path through all vertices of `C` whose interior avoids
`H`; completing it through `H` contradicts maximality of `C`.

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

namespace ProofGen.Conjecture199.BJCompLemma5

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
open ProofGen.Conjecture199.BJCompLemma4_6
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Segment predicates on `L_1 = C[u_1,w_1]` -/

/-- Closed segment `C[u_1,w_1]`. -/
def InClosedSeg {L : ℕ} (a b t : Fin L) : Prop :=
  1 ≤ pos a t ∧ pos a t < pos a b

/-- Half-open segment `C(u_1,w_1]` (omitting `u_1`). -/
def InLeftOpenSeg {L : ℕ} (a b t : Fin L) : Prop :=
  1 < pos a t ∧ pos a t < pos a b

/-- Half-open segment `C[u_1,w_1)` (omitting `w_1`). -/
def InRightOpenSeg {L : ℕ} (a b t : Fin L) : Prop :=
  1 ≤ pos a t ∧ pos a t + 1 < pos a b

lemma InClosedSeg.pos_lt {L : ℕ} {a b t : Fin L} (h : InClosedSeg a b t) :
    pos a t < pos a b := h.2

lemma InLeftOpenSeg.toClosed {L : ℕ} {a b t : Fin L} (h : InLeftOpenSeg a b t) :
    InClosedSeg a b t := ⟨le_of_lt h.1, h.2⟩

lemma InRightOpenSeg.toClosed {L : ℕ} {a b t : Fin L} (h : InRightOpenSeg a b t) :
    InClosedSeg a b t := ⟨h.1, lt_of_le_of_lt (Nat.le_succ (pos a t)) h.2⟩

lemma pos_cSucc_a_of_next {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b : Fin L} (hmax : IsLongestCycle G L cyc) (hnext : IsNextAtt G cyc H a b) :
    pos a (cSucc a) = 1 :=
  pos_cSucc_self hmax.1.1 a

lemma pos_cPred_b_of_next {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b) :
    pos a (cPred b) = pos a b - 1 := by
  simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne

/-- Consecutive attachments have forward distance at most `L - 2`. -/
lemma next_fdist_le_sub_two {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b) :
    fdist a b ≤ L - 2 := by
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hdpos : 0 < fdist a b := hnext.fdist_pos
  have hdlt : fdist a b < L := fdist_lt a b
  have hposa : pos a a < pos a b := by
    rw [pos_self]
    simpa [pos] using hdpos
  have hba : fdist b a = L - fdist a b := by
    have h := fdist_eq_wrap_of_pos_gt a b a hposa
    rw [pos_self, Nat.add_zero] at h
    simpa [pos] using h
  have hbapos : 0 < fdist b a := fdist_pos_of_ne hnext.ne.symm
  have hbane1 : fdist b a ≠ 1 := by
    intro h1
    have hiter : (next^[1]) b = a := by
      simpa [h1] using next_iter_fdist b a
    have hsucc : cSucc b = a := by
      rw [cSucc_eq_next]
      simpa using hiter
    exact false_of_att_consec hmax hconn hdisj hnext.att_b (by simpa [hsucc] using hnext.att_a)
  omega

/-- A cycle position different from the base is at most `L - 2` if it is an attachment. -/
lemma att_pos_le_sub_two {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a c : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (ha : AttIdx G cyc H a) (hc : AttIdx G cyc H c) (hca : c ≠ a) :
    pos a c ≤ L - 2 := by
  have hp_pos : 0 < pos a c := by
    simpa [pos] using fdist_pos_of_ne (Ne.symm hca)
  have hp_lt : pos a c < L := pos_lt a c
  by_contra hgt
  have hp_eq : pos a c = L - 1 := by omega
  have hposa : 0 < pos a c := hp_pos
  have hfd_ca : fdist c a = L - pos a c := by
    have hcond : pos a a < pos a c := by rw [pos_self]; exact hposa
    have h := fdist_eq_wrap_of_pos_gt a c a hcond
    rw [pos_self, Nat.add_zero] at h
    simpa [pos] using h
  have hca1 : fdist c a = 1 := by omega
  have hiter : (next^[1]) c = a := by
    simpa [hca1] using next_iter_fdist c a
  have hsucc : cSucc c = a := by
    rw [cSucc_eq_next]
    simpa using hiter
  exact false_of_att_consec hmax hconn hdisj hc (by simpa [hsucc] using ha)

/-- Any attachment different from `a` lies at position between `pos a b` and `L-2`. -/
lemma att_pos_bounds_of_next {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hc : AttIdx G cyc H c) (hca : c ≠ a) :
    pos a b ≤ pos a c ∧ pos a c ≤ L - 2 := by
  have h1 : pos a b ≤ pos a c := by
    have := hnext.min hc hca
    simpa [pos] using this
  have h2 := att_pos_le_sub_two hmax hconn hdisj hnext.att_a hc hca
  exact ⟨h1, h2⟩

/-- Successor position of any attachment different from `a`. -/
lemma att_succ_pos_of_next {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b c : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hc : AttIdx G cyc H c) (hca : c ≠ a) :
    pos a (cSucc c) = pos a c + 1 ∧ pos a (cSucc c) ≤ L - 1 := by
  have hL : 3 ≤ L := hmax.1.1
  have hb := att_pos_bounds_of_next hmax hconn hdisj hnext hc hca
  have hlt : pos a c + 1 < L := by omega
  have hpos : pos a (cSucc c) = pos a c + 1 := pos_cSucc_of_lt hL hlt
  exact ⟨hpos, by omega⟩

/-- The next attachment after `j ≠ a` does not equal the next attachment after `a`. -/
lemma IsNextAtt.att_b_ne_of_ne_att_a {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b j jn : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn) (hja : j ≠ a) :
    jn ≠ b := by
  intro hEq
  have hjb : j ≠ b := by
    intro h
    exact hnextj.ne (h.trans hEq.symm)
  have hposj : pos a b ≤ pos a j := by
    have := hnext.min hnextj.att_a hja
    simpa [pos] using this
  have hposb : 0 < pos a b := by
    simpa [pos] using hnext.fdist_pos
  have hposj_gt : pos a j ≠ pos a b := fun h => hjb (pos_injective a h)
  have hpb_lt_pj : pos a b < pos a j := by omega
  have hposj_pos : 0 < pos a j := by omega
  have hfd_ja : fdist j a = L - pos a j := by
    have hcond : pos a a < pos a j := by rw [pos_self]; exact hposj_pos
    have h := fdist_eq_wrap_of_pos_gt a j a hcond
    rw [pos_self, Nat.add_zero] at h
    simpa [pos] using h
  have hfd_jb : fdist j b = L - pos a j + pos a b := by
    simpa [pos] using fdist_eq_wrap_of_pos_gt a j b hpb_lt_pj
  have hle : fdist j jn ≤ fdist j a := hnextj.min hnext.att_a hja.symm
  rw [hEq, hfd_jb, hfd_ja] at hle
  omega

/-- Position and order facts for `j, jn` when a later attachment `i` exists. -/
lemma next_att_pos_of_later {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b j jn i : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hi : AttIdx G cyc H i)
    (hji : pos a j < pos a i)
    (hja : j ≠ a) :
    jn ≠ a ∧ pos a j < pos a jn ∧ pos a jn ≤ pos a i := by
  have hpb_pos : 0 < pos a b := by
    simpa [pos] using hnext.fdist_pos
  have hpj_ge : pos a b ≤ pos a j := by
    have := hnext.min hnextj.att_a hja
    simpa [pos] using this
  have hpj_pos : 0 < pos a j := by omega
  have hpi_pos : 0 < pos a i := by omega
  have hi_ne_j : i ≠ j := by
    intro h
    subst h
    exact lt_irrefl _ hji
  have hjn_ne_a : jn ≠ a := by
    intro hEq
    have hle : fdist j jn ≤ fdist j i := hnextj.min hi hi_ne_j
    have hfd_ja : fdist j a = L - pos a j := by
      have hcond : pos a a < pos a j := by rw [pos_self]; exact hpj_pos
      have h := fdist_eq_wrap_of_pos_gt a j a hcond
      rw [pos_self, Nat.add_zero] at h
      simpa [pos] using h
    have hfd_ji : fdist j i = pos a i - pos a j := by
      have hle' : pos a j ≤ pos a i := le_of_lt hji
      have h := fdist_eq_sub_of_pos_le a j i hle'
      simpa [pos] using h
    rw [hEq, hfd_ja, hfd_ji] at hle
    have h1 : (L - pos a j) + pos a j ≤ (pos a i - pos a j) + pos a j :=
      Nat.add_le_add_right hle _
    have hpjleL : pos a j ≤ L := le_of_lt (pos_lt a j)
    have hpjlepi : pos a j ≤ pos a i := le_of_lt hji
    rw [Nat.sub_add_cancel hpjleL, Nat.sub_add_cancel hpjlepi] at h1
    have hpi_lt : pos a i < L := pos_lt a i
    omega
  have hjn_pos : 0 < pos a jn := by
    by_contra hnot
    have h0 : pos a jn = 0 := by omega
    apply hjn_ne_a
    apply pos_injective a
    rw [h0, pos_self]
  have hpj_lt_pjn : pos a j < pos a jn := by
    have hne : pos a j ≠ pos a jn := by
      intro h
      exact hnextj.ne (pos_injective a h)
    by_contra hnot
    have hlt : pos a jn < pos a j := by omega
    have hle : fdist j jn ≤ fdist j a := hnextj.min hnext.att_a hja.symm
    have hfd_ja : fdist j a = L - pos a j := by
      have hcond : pos a a < pos a j := by rw [pos_self]; exact hpj_pos
      have h := fdist_eq_wrap_of_pos_gt a j a hcond
      rw [pos_self, Nat.add_zero] at h
      simpa [pos] using h
    have hfd_jjn : fdist j jn = L - pos a j + pos a jn := by
      simpa [pos] using fdist_eq_wrap_of_pos_gt a j jn hlt
    rw [hfd_jjn, hfd_ja] at hle
    omega
  have hpjn_le_pi : pos a jn ≤ pos a i := by
    have hle : fdist j jn ≤ fdist j i := hnextj.min hi hi_ne_j
    have hfd_jjn : fdist j jn = pos a jn - pos a j := by
      have hle' : pos a j ≤ pos a jn := le_of_lt hpj_lt_pjn
      have h := fdist_eq_sub_of_pos_le a j jn hle'
      simpa [pos] using h
    have hfd_ji : fdist j i = pos a i - pos a j := by
      have hle' : pos a j ≤ pos a i := le_of_lt hji
      have h := fdist_eq_sub_of_pos_le a j i hle'
      simpa [pos] using h
    rw [hfd_jjn, hfd_ji] at hle
    omega
  exact ⟨hjn_ne_a, hpj_lt_pjn, hpjn_le_pi⟩

/-! ## Spanning-path contradiction -/

/-- If a simple path between two distinct attachment vertices visits every vertex
of the longest cycle and avoids `H`, then completing it through `H` gives a longer
cycle. -/
lemma false_of_spanning_path {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {s t : Fin L} (hs : AttIdx G cyc H s) (ht : AttIdx G cyc H t) (hst : s ≠ t)
    (P : G.Walk (cyc s) (cyc t)) (hP : P.IsPath)
    (hall : ∀ i : Fin L, cyc i ∈ P.support)
    (hnotH : ∀ z ∈ P.support, z ∉ H) : False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  obtain ⟨Q, z, hzQ, hzs, hzt, hzH⟩ := exists_HPath hcyc hconn hdisj hs ht hst
  have hQlen : 2 ≤ Q.p.length := HPath.length_ge_two Q hzQ hzs hzt
  have hPlen : L ≤ P.length + 1 := by
    have hsub : Finset.univ.image cyc ⊆ P.support.toFinset := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [List.mem_toFinset]
      exact hall i
    have himg : (Finset.univ.image cyc).card = L := by
      rw [Finset.card_image_of_injective _ hcyc]
      simp
    have hcard := Finset.card_le_card hsub
    rw [himg] at hcard
    have htof : P.support.toFinset.card = P.support.length :=
      List.toFinset_card_of_nodup hP.support_nodup
    have hlen := P.length_support
    omega
  let Qs : HPath G cyc H (cyc t) (cyc s) := Q.symm
  have hdisjTails : P.support.tail.Disjoint Qs.p.support.tail := by
    rw [List.disjoint_left]
    intro w hwP hwQ
    have hwS : w ∈ P.support := List.mem_of_mem_tail hwP
    by_cases hwC : Cmem cyc w
    · have hweq : w = cyc s := Qs.Cmem_of_mem_tail hdisj hwQ hwC
      exact start_not_mem_tail hP (hweq ▸ hwP)
    · have hwH : w ∈ H := Qs.mem_H_of_mem_tail hwQ hwC
      exact (hnotH w hwS) hwH
  have hQslen : Qs.p.length = Q.p.length := by
    dsimp only [Qs, HPath.symm]
    rw [Walk.length_reverse]
  have hPgt : 1 < P.length := by omega
  have hQgt : 1 < Qs.p.length := by omega
  have hlong : L < P.length + Qs.p.length := by omega
  exact false_of_two_paths' hmax hP Qs.isPath hdisjTails hPgt hQgt hlong

/-! ## Arcs sharing an interior vertex -/

/-- Two arcs sharing an interior vertex yield an arc between their start vertices. -/
def arc_between_starts_of_share_interior {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x1 y1 x2 y2 z : V}
    (A : Arc G cyc H x1 y1) (B : Arc G cyc H x2 y2)
    (hzA : z ∈ A.p.support) (hzx1 : z ≠ x1) (hzy1 : z ≠ y1)
    (hzB : z ∈ B.p.support) (hzx2 : z ≠ x2) (hzy2 : z ≠ y2) :
    Arc G cyc H x1 x2 := by
  let w : G.Walk x1 x2 :=
    (A.p.takeUntil z hzA).append (B.p.takeUntil z hzB).reverse
  refine Arc.ofWalk w ?_
  intro u hu hux1 hux2
  rw [Walk.support_append] at hu
  rcases List.mem_append.mp hu with h1 | h2
  · exact A.takeUntil_interior hzA hzx1 hzy1 u h1 hux1
  · have hu2 : u ∈ (B.p.takeUntil z hzB).support := by
      have h := List.mem_of_mem_tail h2
      simpa using h
    exact B.takeUntil_interior hzB hzx2 hzy2 u hu2 hux2

/-- Two arcs sharing an interior vertex yield an arc between their end vertices. -/
def arc_between_ends_of_share_interior {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x1 y1 x2 y2 z : V}
    (A : Arc G cyc H x1 y1) (B : Arc G cyc H x2 y2)
    (hzA : z ∈ A.p.support) (hzx1 : z ≠ x1) (hzy1 : z ≠ y1)
    (hzB : z ∈ B.p.support) (hzx2 : z ≠ x2) (hzy2 : z ≠ y2) :
    Arc G cyc H y1 y2 := by
  have hzAr : z ∈ A.p.reverse.support := by simpa using hzA
  have hzBr : z ∈ B.p.reverse.support := by simpa using hzB
  have h := arc_between_starts_of_share_interior A.symm B.symm
    hzAr hzy1 hzx1 hzBr hzy2 hzx2
  simpa only [Arc.symm] using h

/-- A cycle vertex which is not an arc endpoint cannot occur in the arc support. -/
lemma cycle_vertex_not_mem_support_of_arc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y w : V} (A : Arc G cyc H x y)
    (hwC : Cmem cyc w) (hwx : w ≠ x) (hwy : w ≠ y) : w ∉ A.p.support := by
  intro hw
  rcases A.mem_support hw with h1 | h2 | h3
  · exact hwx h1
  · exact hwy h2
  · exact h3.1 hwC

/-- An arc whose endpoint is the cycle vertex `y` contains no edge from `y` to a
different cycle vertex other than its other endpoint. -/
lemma not_mem_edges_of_arc_cycle_other {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y w : V} (A : Arc G cyc H x y)
    (hyC : Cmem cyc y) (hwC : Cmem cyc w) (hwx : w ≠ x) (hwy : w ≠ y) :
    s(y, w) ∉ A.p.edges := by
  intro he
  obtain ⟨k, hk, hks⟩ := (Walk.mk_mem_edges_iff_exists A.p).mp he
  rw [Sym2.eq_iff] at hks
  have hwS : w ∈ A.p.support := by
    rcases hks with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]
      exact Walk.getVert_mem_support A.p (k + 1)
    · rw [← h1]
      exact Walk.getVert_mem_support A.p k
  exact cycle_vertex_not_mem_support_of_arc A hwC hwx hwy hwS

/-! ## Tail disjointness of arcs -/

/-- Tails of two arcs with cycle endpoints and no common interior vertex are disjoint. -/
lemma arc_tail_disjoint_of_no_share_interior {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x1 y1 x2 y2 : V}
    (A : Arc G cyc H x1 y1) (B : Arc G cyc H x2 y2)
    (hy1C : Cmem cyc y1) (hy2C : Cmem cyc y2) (hne : y1 ≠ y2)
    (hno : ∀ z, z ∈ A.p.support → z ≠ x1 → z ≠ y1 →
      z ∈ B.p.support → z ≠ x2 → z ≠ y2 → False) :
    A.p.support.tail.Disjoint B.p.support.tail := by
  rw [List.disjoint_left]
  intro z hzA hzB
  by_cases hzC : Cmem cyc z
  · have h1 := arc_Cmem_of_mem_tail A hy1C hzA hzC
    have h2 := arc_Cmem_of_mem_tail B hy2C hzB hzC
    exact hne (h1.symm.trans h2)
  · have hzSA : z ∈ A.p.support := List.mem_of_mem_tail hzA
    have hzSB : z ∈ B.p.support := List.mem_of_mem_tail hzB
    have hzx1 : z ≠ x1 := fun h => start_not_mem_tail A.isPath (h ▸ hzA)
    have hzy1 : z ≠ y1 := fun h => hzC (h ▸ hy1C)
    have hzx2 : z ≠ x2 := fun h => start_not_mem_tail B.isPath (h ▸ hzB)
    have hzy2 : z ≠ y2 := fun h => hzC (h ▸ hy2C)
    exact hno z hzSA hzx1 hzy1 hzSB hzx2 hzy2

/-- Variant with the first arc reversed. -/
lemma arc_reverse_tail_disjoint_of_no_share_interior {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {x1 y1 x2 y2 : V}
    (A : Arc G cyc H x1 y1) (B : Arc G cyc H x2 y2)
    (hx1C : Cmem cyc x1) (hy1C : Cmem cyc y1) (hy2C : Cmem cyc y2) (hne : x1 ≠ y2)
    (hno : ∀ z, z ∈ A.p.support → z ≠ x1 → z ≠ y1 →
      z ∈ B.p.support → z ≠ x2 → z ≠ y2 → False) :
    A.p.reverse.support.tail.Disjoint B.p.support.tail := by
  rw [List.disjoint_left]
  intro z hzAr hzB
  by_cases hzC : Cmem cyc z
  · have h1 := arc_reverse_Cmem_of_mem_tail A hx1C hzAr hzC
    have h2 := arc_Cmem_of_mem_tail B hy2C hzB hzC
    exact hne (h1.symm.trans h2)
  · have hzSA : z ∈ A.p.support := by
      have h := List.mem_of_mem_tail hzAr
      simpa using h
    have hzSB : z ∈ B.p.support := List.mem_of_mem_tail hzB
    have hzx1 : z ≠ x1 := fun h => hzC (h ▸ hx1C)
    have hzy1 : z ≠ y1 := fun h => hzC (h ▸ hy1C)
    have hzx2 : z ≠ x2 := fun h => start_not_mem_tail B.isPath (h ▸ hzB)
    have hzy2 : z ≠ y2 := fun h => hzC (h ▸ hy2C)
    exact hno z hzSA hzx1 hzy1 hzSB hzx2 hzy2

/-! ## Common-interior obstruction lemmas -/

/-- Two arcs starting at successors of distinct attachments cannot share an
interior vertex (Lemma 1, U-U case). -/
lemma shared_interior_false_of_USucc_starts {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {p q : Fin L} (hpq : p ≠ q) (hp : AttIdx G cyc H p) (hq : AttIdx G cyc H q)
    {y1 y2 z : V}
    (A : Arc G cyc H (cyc (cSucc p)) y1) (B : Arc G cyc H (cyc (cSucc q)) y2)
    (hzA : z ∈ A.p.support) (hzxA : z ≠ cyc (cSucc p)) (hzyA : z ≠ y1)
    (hzB : z ∈ B.p.support) (hzxB : z ≠ cyc (cSucc q)) (hzyB : z ≠ y2) : False :=
  no_arc_USucc_distinct hmax hconn hdisj hpq hp hq
    (arc_between_starts_of_share_interior A B hzA hzxA hzyA hzB hzxB hzyB)

/-- Two arcs ending at predecessors of distinct attachments cannot share an
interior vertex (Lemma 1, W-W case). -/
lemma shared_interior_false_of_WPred_ends {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {p q : Fin L} (hpq : p ≠ q) (hp : AttIdx G cyc H p) (hq : AttIdx G cyc H q)
    {x1 x2 z : V}
    (A : Arc G cyc H x1 (cyc (cPred p))) (B : Arc G cyc H x2 (cyc (cPred q)))
    (hzA : z ∈ A.p.support) (hzxA : z ≠ x1) (hzyA : z ≠ cyc (cPred p))
    (hzB : z ∈ B.p.support) (hzxB : z ≠ x2) (hzyB : z ≠ cyc (cPred q)) : False :=
  no_arc_WPred_distinct hmax hconn hdisj hpq hp hq
    (arc_between_ends_of_share_interior A B hzA hzxA hzyA hzB hzxB hzyB)

/-- Two arcs starting at consecutive cycle vertices cannot share an interior vertex. -/
lemma shared_interior_false_of_consec_starts {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    {i : Fin L} {y1 y2 z : V}
    (A : Arc G cyc H (cyc i) y1) (B : Arc G cyc H (cyc (cSucc i)) y2)
    (hzA : z ∈ A.p.support) (hzxA : z ≠ cyc i) (hzyA : z ≠ y1)
    (hzB : z ∈ B.p.support) (hzxB : z ≠ cyc (cSucc i)) (hzyB : z ≠ y2) : False :=
  false_of_arc_share_interior_of_consec hmax A B hzA hzxA hzyA hzB hzxB hzyB

/-- Two arcs ending at consecutive cycle vertices cannot share an interior vertex. -/
lemma shared_interior_false_of_consec_ends {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    {i : Fin L} {x1 x2 z : V}
    (A : Arc G cyc H x1 (cyc i)) (B : Arc G cyc H x2 (cyc (cSucc i)))
    (hx1_ne : x1 ≠ cyc (cSucc i)) (hx2_ne : x2 ≠ cyc i)
    (hzA : z ∈ A.p.support) (hzxA : z ≠ x1) (hzyA : z ≠ cyc i)
    (hzB : z ∈ B.p.support) (hzxB : z ≠ x2) (hzyB : z ≠ cyc (cSucc i)) : False := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hne12 : cyc i ≠ cyc (cSucc i) := by
    intro h
    exact cSucc_ne_self hL i (hcyc h).symm
  let C : Arc G cyc H (cyc i) (cyc (cSucc i)) :=
    arc_between_ends_of_share_interior A B hzA hzxA hzyA hzB hzxB hzyB
  have hzAr : z ∈ A.p.reverse.support := by simpa using hzA
  have hzBr : z ∈ B.p.reverse.support := by simpa using hzB
  let w : G.Walk (cyc i) (cyc (cSucc i)) :=
    (A.p.reverse.takeUntil z hzAr).append (B.p.reverse.takeUntil z hzBr).reverse
  have hCp : C.p = w.toPath := by rfl
  have hnoedgeW : s(cyc i, cyc (cSucc i)) ∉ w.edges := by
    have hA0 := not_mem_edges_of_arc_cycle_other A ⟨i, rfl⟩ ⟨cSucc i, rfl⟩
      hx1_ne.symm (fun h => hne12 h.symm)
    have hA : s(cyc i, cyc (cSucc i)) ∉ A.p.edges := hA0
    have hB0 := not_mem_edges_of_arc_cycle_other B ⟨cSucc i, rfl⟩ ⟨i, rfl⟩
      hx2_ne.symm (fun h => hne12 h)
    have hB : s(cyc i, cyc (cSucc i)) ∉ B.p.edges := by
      rw [show s(cyc i, cyc (cSucc i)) = s(cyc (cSucc i), cyc i) from Sym2.eq_swap]
      exact hB0
    intro he
    rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
    rcases he with h1 | h2
    · have h1' := Walk.edges_takeUntil_subset_edges A.p.reverse hzAr h1
      rw [Walk.edges_reverse, List.mem_reverse] at h1'
      exact hA h1'
    · have h2' := Walk.edges_takeUntil_subset_edges B.p.reverse hzBr h2
      rw [Walk.edges_reverse, List.mem_reverse] at h2'
      exact hB h2'
  have hnoedgeC : s(cyc i, cyc (cSucc i)) ∉ C.p.edges := by
    rw [hCp]
    intro he
    exact hnoedgeW (Walk.edges_toPath_subset_edges w he)
  have hlenC : 2 ≤ C.p.length :=
    IsPath.length_ge_two_of_no_edge C.isPath hne12 hnoedgeC
  exact false_of_arc_length_ge_two_consec hmax C hlenC

/-! ## Segment membership helpers -/

lemma InInner.of_fdist_bounds {L : ℕ} {a b t : Fin L}
    (h2 : 2 ≤ fdist a t) (h3 : fdist a t + 2 ≤ fdist a b) : InInner a b t :=
  ⟨by omega, h2, h3⟩

lemma InInner.toLeftOpen {L : ℕ} {a b t : Fin L} (h : InInner a b t) :
    InLeftOpenSeg a b t := by
  simp only [InInner, InLeftOpenSeg, pos] at h ⊢
  exact ⟨by omega, by omega⟩

lemma InInner.toRightOpen {L : ℕ} {a b t : Fin L} (h : InInner a b t) :
    InRightOpenSeg a b t := by
  simp only [InInner, InRightOpenSeg, pos] at h ⊢
  exact ⟨by omega, by omega⟩

lemma InInner.toClosedSeg {L : ℕ} {a b t : Fin L} (h : InInner a b t) :
    InClosedSeg a b t := InLeftOpenSeg.toClosed (InInner.toLeftOpen h)

lemma InLeftOpenSeg.inInner_or_w1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b t : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (h : InLeftOpenSeg a b t) :
    InInner a b t ∨ t = cPred b := by
  rcases h with ⟨h1, h2⟩
  simp only [pos] at h1 h2
  by_cases ht : t = cPred b
  · exact Or.inr ht
  · left
    have hw : fdist a (cPred b) = fdist a b - 1 := by
      simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
    have htpos : fdist a t ≠ fdist a b - 1 := by
      intro he
      apply ht
      apply pos_injective a
      rw [pos, he, pos, hw]
    apply InInner.of_fdist_bounds
    · omega
    · omega

lemma InRightOpenSeg.inInner_or_u1 {L : ℕ} {a b t : Fin L}
    (hu : pos a (cSucc a) = 1)
    (h : InRightOpenSeg a b t) :
    InInner a b t ∨ t = cSucc a := by
  rcases h with ⟨h1, h2⟩
  simp only [pos] at h1 h2
  by_cases ht : t = cSucc a
  · exact Or.inr ht
  · left
    have hu' : fdist a (cSucc a) = 1 := by simpa [pos] using hu
    have htpos : fdist a t ≠ 1 := by
      intro he
      apply ht
      apply pos_injective a
      rw [pos, he, pos, hu']
    apply InInner.of_fdist_bounds
    · omega
    · omega

lemma InClosedSeg.inInner_or_u1_or_w1 {L : ℕ} {a b t : Fin L}
    (hu : pos a (cSucc a) = 1)
    (hw : pos a (cPred b) = pos a b - 1)
    (h : InClosedSeg a b t) :
    InInner a b t ∨ t = cSucc a ∨ t = cPred b := by
  rcases h with ⟨hpos1, hpos2⟩
  simp only [pos] at hpos1 hpos2
  by_cases h1 : t = cSucc a
  · exact Or.inr (Or.inl h1)
  · by_cases h2 : t = cPred b
    · exact Or.inr (Or.inr h2)
    · left
      have hu' : fdist a (cSucc a) = 1 := by simpa [pos] using hu
      have hw' : fdist a (cPred b) = fdist a b - 1 := by simpa [pos] using hw
      have ht1 : fdist a t ≠ 1 := by
        intro he
        apply h1
        apply pos_injective a
        rw [pos, he, pos, hu']
      have ht2 : fdist a t ≠ fdist a b - 1 := by
        intro he
        apply h2
        apply pos_injective a
        rw [pos, he, pos, hw']
      apply InInner.of_fdist_bounds
      · omega
      · omega

/-! ## Arc splicing through a shared interior vertex -/

lemma start_not_mem_dropUntil_support {G : SimpleGraph V} {u v z : V}
    {p : G.Walk u v} (hp : p.IsPath) (hz : z ∈ p.support) (hzu : z ≠ u) :
    u ∉ (p.dropUntil z hz).support := by
  intro hu_drop
  have hsup : p.support =
      (p.takeUntil z hz).support ++ (p.dropUntil z hz).support.tail := by
    calc p.support = ((p.takeUntil z hz).append (p.dropUntil z hz)).support :=
          congrArg Walk.support (Walk.take_spec p hz).symm
      _ = (p.takeUntil z hz).support ++ (p.dropUntil z hz).support.tail :=
          Walk.support_append _ _
  have hu_tail : u ∈ (p.dropUntil z hz).support.tail := by
    have hcons := Walk.cons_tail_support (p.dropUntil z hz)
    rw [← hcons] at hu_drop
    rcases List.mem_cons.mp hu_drop with h | h
    · exact absurd h hzu.symm
    · exact h
  have hu_left : u ∈ (p.takeUntil z hz).support := Walk.start_mem_support _
  have hnd := hp.support_nodup
  rw [hsup] at hnd
  have hdisj := (List.nodup_append.mp hnd).2.2
  exact (hdisj u hu_left u hu_tail) rfl

/-- Splicing the reverse prefix of the first arc with the suffix of the second
arc at a shared interior vertex yields an arc between their end vertices. -/
def arc_ends_of_shared_interior {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x1 y1 x2 y2 z : V}
    (A : Arc G cyc H x1 y1) (B : Arc G cyc H x2 y2)
    (hzA : z ∈ A.p.support) (hzx1 : z ≠ x1) (hzy1 : z ≠ y1)
    (hzB : z ∈ B.p.support) (hzx2 : z ≠ x2) (hzy2 : z ≠ y2) :
    Arc G cyc H y1 y2 := by
  have hzAr : z ∈ A.p.reverse.support := by simpa using hzA
  let w : G.Walk y1 y2 :=
    (A.p.reverse.takeUntil z hzAr).append (B.p.dropUntil z hzB)
  refine Arc.ofWalk w ?_
  intro u hu huy1 huy2
  rw [Walk.support_append] at hu
  rcases List.mem_append.mp hu with h1 | h2
  · have hpre : u ∈ (A.p.reverse.takeUntil z hzAr).support := h1
    exact A.symm.takeUntil_interior hzAr hzy1 hzx1 u hpre huy1
  · have h2' : u ∈ (B.p.dropUntil z hzB).support := by
      rw [← Walk.cons_tail_support (B.p.dropUntil z hzB)]
      exact List.mem_cons_of_mem _ h2
    have hBsup : u ∈ B.p.support :=
      Walk.support_dropUntil_subset_support B.p hzB h2'
    have hu_x2 : u ≠ x2 := by
      intro he
      subst he
      exact start_not_mem_dropUntil_support B.isPath hzB hzx2 h2'
    exact B.interior u hBsup hu_x2 huy2

/-! ## Simple paths along an adjacency list -/

/-- A finite list of consecutive adjacent vertices starting at a given vertex. -/
inductive AdjList (G : SimpleGraph V) : V → List V → Prop
  | nil (x : V) : AdjList G x []
  | cons {x y : V} {ys : List V} : G.Adj x y → AdjList G y ys → AdjList G x (y :: ys)

lemma exists_path_of_adjList {G : SimpleGraph V} {start : V} {l : List V}
    (h : AdjList G start l) (hnd : (start :: l).Nodup) :
    ∃ e : V, ∃ w : G.Walk start e,
      w.IsPath ∧ w.support = start :: l := by
  revert hnd
  induction h with
  | nil x =>
      intro _
      exact ⟨x, Walk.nil, Walk.IsPath.nil, rfl⟩
  | cons hadj hrest ih =>
      rename_i x y ys
      intro hnd
      have hnd_tail : (y :: ys).Nodup := (List.nodup_cons.mp hnd).2
      obtain ⟨e, w, hwpath, hwsup⟩ := ih hnd_tail
      have hxnot : x ∉ w.support := by
        rw [hwsup]
        exact (List.nodup_cons.mp hnd).1
      refine ⟨e, Walk.cons hadj w, ?_, ?_⟩
      · exact hwpath.cons hxnot
      · rw [Walk.support_cons, hwsup]

lemma exists_path_of_adjList_to_last {G : SimpleGraph V} {start last : V}
    (pre : List V) (h : AdjList G start (pre ++ [last]))
    (hnd : (start :: (pre ++ [last])).Nodup) :
    ∃ w : G.Walk start last, w.IsPath ∧ w.support = start :: (pre ++ [last]) := by
  obtain ⟨e, w, hwpath, hwsup⟩ := exists_path_of_adjList h hnd
  have he : e = last := by
    have hwlast : w.support.getLast? = some e := by
      rw [List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil w), Walk.getLast_support]
    have hEq : w.support.getLast? = (start :: (pre ++ [last])).getLast? :=
      congrArg List.getLast? hwsup
    rw [hwlast] at hEq
    have hgl : (start :: (pre ++ [last])).getLast? = some last := by
      have h1 : pre ++ [last] ≠ [] := by simp
      have h2 : [last] ≠ [] := by simp
      change ([start] ++ (pre ++ [last])).getLast? = some last
      rw [List.getLast?_append_of_ne_nil _ h1]
      rw [List.getLast?_append_of_ne_nil pre h2]
      rfl
    rw [hgl] at hEq
    exact Option.some.inj hEq
  refine ⟨w.copy rfl he, ?_, ?_⟩
  · rwa [Walk.isPath_copy]
  · rw [Walk.support_copy, hwsup]

/-! ## Adjacency lists inside the clique `C(u_1,w_1)` -/

lemma adj_w1_inner {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {t : Fin L} (ht : InInner a b t) :
    G.Adj (cyc (cPred b)) (cyc t) :=
  ((lemma4_4 hmax hconn hdisj hnext halpha B0 ht).1).symm

lemma adj_inner_w1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {t : Fin L} (ht : InInner a b t) :
    G.Adj (cyc t) (cyc (cPred b)) :=
  (lemma4_4 hmax hconn hdisj hnext halpha B0 ht).1

lemma adj_inner_u1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {t : Fin L} (ht : InInner a b t) :
    G.Adj (cyc t) (cyc (cSucc a)) :=
  (lemma4_4 hmax hconn hdisj hnext halpha B0 ht).2

lemma adj_u1_inner {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {t : Fin L} (ht : InInner a b t) :
    G.Adj (cyc (cSucc a)) (cyc t) :=
  ((lemma4_4 hmax hconn hdisj hnext halpha B0 ht).2).symm

lemma adj_inner_inner {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {x y : Fin L} (hx : InInner a b x) (hy : InInner a b y) (hne : x ≠ y) :
    G.Adj (cyc x) (cyc y) :=
  lemma4_5 hmax hconn hdisj hnext halpha B0 hx hy hne

lemma adjList_from_inner {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (s : Fin L) (hs : InInner a b s) :
    ∀ (l : List (Fin L)), (s :: l).Nodup → (∀ t ∈ l, InInner a b t) →
      AdjList G (cyc s) (l.map cyc) := by
  intro l
  revert s
  induction l with
  | nil =>
      intro s hs _ _
      exact AdjList.nil (cyc s)
  | cons t ts ih =>
      intro s hs hnd hl
      have hnd' := List.nodup_cons.mp hnd
      have hst : s ≠ t := by
        intro hEq
        apply hnd'.1
        rw [hEq]
        exact List.mem_cons_self ..
      have ht : InInner a b t := hl t (by simp)
      have htail : (∀ u ∈ ts, InInner a b u) := by
        intro u hu
        exact hl u (by simp [hu])
      have hadj : G.Adj (cyc s) (cyc t) :=
        adj_inner_inner hmax hconn hdisj hnext halpha B0 hs ht hst
      exact AdjList.cons hadj (ih t ht hnd'.2 htail)

lemma adjList_from_inner_to_u1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (s : Fin L) (hs : InInner a b s) :
    ∀ (l : List (Fin L)), (s :: l).Nodup → (∀ t ∈ l, InInner a b t) →
      AdjList G (cyc s) ((l ++ [cSucc a]).map cyc) := by
  intro l
  revert s
  induction l with
  | nil =>
      intro s hs _ _
      have hnil : ([] ++ [cSucc a]).map cyc = [cyc (cSucc a)] := rfl
      rw [hnil]
      exact AdjList.cons (adj_inner_u1 hmax hconn hdisj hnext halpha B0 hs)
        (AdjList.nil _)
  | cons t ts ih =>
      intro s hs hnd hl
      have hnd' := List.nodup_cons.mp hnd
      have hst : s ≠ t := by
        intro hEq
        apply hnd'.1
        rw [hEq]
        exact List.mem_cons_self ..
      have ht : InInner a b t := hl t (by simp)
      have htail : (∀ u ∈ ts, InInner a b u) := by
        intro u hu
        exact hl u (by simp [hu])
      have hadj : G.Adj (cyc s) (cyc t) :=
        adj_inner_inner hmax hconn hdisj hnext halpha B0 hs ht hst
      have hrec := ih t ht hnd'.2 htail
      simpa only [List.cons_append, List.map_cons] using AdjList.cons hadj hrec

lemma adjList_from_inner_to_u1_x {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (s : Fin L) (hs : InInner a b s) (x : Fin L) (hx : InInner a b x) :
    ∀ (l : List (Fin L)), (s :: l).Nodup → (∀ t ∈ l, InInner a b t) →
      AdjList G (cyc s) ((l ++ [cSucc a, x]).map cyc) := by
  intro l
  revert s
  induction l with
  | nil =>
      intro s hs _ _
      have hnil : ([] ++ [cSucc a, x]).map cyc =
          cyc (cSucc a) :: [cyc x] := rfl
      rw [hnil]
      exact AdjList.cons (adj_inner_u1 hmax hconn hdisj hnext halpha B0 hs)
        (AdjList.cons (adj_u1_inner hmax hconn hdisj hnext halpha B0 hx)
          (AdjList.nil _))
  | cons t ts ih =>
      intro s hs hnd hl
      have hnd' := List.nodup_cons.mp hnd
      have hst : s ≠ t := by
        intro hEq
        apply hnd'.1
        rw [hEq]
        exact List.mem_cons_self ..
      have ht : InInner a b t := hl t (by simp)
      have htail : (∀ u ∈ ts, InInner a b u) := by
        intro u hu
        exact hl u (by simp [hu])
      have hadj : G.Adj (cyc s) (cyc t) :=
        adj_inner_inner hmax hconn hdisj hnext halpha B0 hs ht hst
      have hrec := ih t ht hnd'.2 htail
      simpa only [List.cons_append, List.map_cons] using AdjList.cons hadj hrec

lemma adjList_inner_to_w1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (s : Fin L) (hs : InInner a b s) :
    ∀ (l : List (Fin L)), (s :: l).Nodup → (∀ t ∈ l, InInner a b t) →
      AdjList G (cyc s) ((l ++ [cPred b]).map cyc) := by
  intro l
  revert s
  induction l with
  | nil =>
      intro s hs _ _
      have hnil : ([] ++ [cPred b]).map cyc = [cyc (cPred b)] := rfl
      rw [hnil]
      exact AdjList.cons (adj_inner_w1 hmax hconn hdisj hnext halpha B0 hs)
        (AdjList.nil _)
  | cons t ts ih =>
      intro s hs hnd hl
      have hnd' := List.nodup_cons.mp hnd
      have hst : s ≠ t := by
        intro hEq
        apply hnd'.1
        rw [hEq]
        exact List.mem_cons_self ..
      have ht : InInner a b t := hl t (by simp)
      have htail : (∀ u ∈ ts, InInner a b u) := by
        intro u hu
        exact hl u (by simp [hu])
      have hadj : G.Adj (cyc s) (cyc t) :=
        adj_inner_inner hmax hconn hdisj hnext halpha B0 hs ht hst
      have hrec := ih t ht hnd'.2 htail
      simpa only [List.cons_append, List.map_cons] using AdjList.cons hadj hrec

lemma adjList_w1_to_inner_to_u1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (s : Fin L) (hs : InInner a b s) (ts : List (Fin L))
    (hnd : (s :: ts).Nodup) (hts : ∀ t ∈ ts, InInner a b t) :
    AdjList G (cyc (cPred b)) (((s :: ts) ++ [cSucc a]).map cyc) := by
  have hadj : G.Adj (cyc (cPred b)) (cyc s) :=
    adj_w1_inner hmax hconn hdisj hnext halpha B0 hs
  have hrec := adjList_from_inner_to_u1 hmax hconn hdisj hnext halpha B0 s hs ts hnd hts
  simpa only [List.cons_append, List.map_cons] using AdjList.cons hadj hrec

lemma adjList_w1_to_inner_to_u1_x {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (s : Fin L) (hs : InInner a b s) (ts : List (Fin L)) (x : Fin L)
    (hx : InInner a b x)
    (hnd : (s :: ts).Nodup) (hts : ∀ t ∈ ts, InInner a b t) :
    AdjList G (cyc (cPred b)) (((s :: ts) ++ [cSucc a, x]).map cyc) := by
  have hadj : G.Adj (cyc (cPred b)) (cyc s) :=
    adj_w1_inner hmax hconn hdisj hnext halpha B0 hs
  have hrec := adjList_from_inner_to_u1_x hmax hconn hdisj hnext halpha B0 s hs x hx ts hnd hts
  simpa only [List.cons_append, List.map_cons] using AdjList.cons hadj hrec

/-! ## Existence and nodup facts for strict interior vertices -/

lemma exists_inner_of_four_le {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (hd : 4 ≤ pos a b) : ∃ t : Fin L, InInner a b t := by
  have hL : 3 ≤ L := hmax.1.1
  have hdL : fdist a b ≤ L - 2 := next_fdist_le_sub_two hmax hconn hdisj hnext
  have hpos_u1 : pos a (cSucc a) = 1 := by simpa [pos] using pos_cSucc_self hL a
  have hL6 : 6 ≤ L := by
    have hdlt : fdist a b < L := fdist_lt a b
    have hdpos : 4 ≤ fdist a b := by simpa [pos] using hd
    omega
  have hlt : pos a (cSucc a) + 1 < L := by omega
  have hpos2 : pos a (cSucc (cSucc a)) = 2 := by
    rw [pos_cSucc_of_lt hL hlt, hpos_u1]
  refine ⟨cSucc (cSucc a), ?_⟩
  apply InInner.of_fdist_bounds
  · have h2 : fdist a (cSucc (cSucc a)) = 2 := by simpa [pos] using hpos2
    omega
  · have h2 : fdist a (cSucc (cSucc a)) = 2 := by simpa [pos] using hpos2
    have hd' : fdist a b = pos a b := rfl
    omega

lemma exists_other_inner_of_five_le {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b x : Fin L} (hnext : IsNextAtt G cyc H a b)
    (hx : InInner a b x) (hd : 5 ≤ pos a b) :
    ∃ y : Fin L, InInner a b y ∧ y ≠ x := by
  have hL : 3 ≤ L := hmax.1.1
  have hdL : fdist a b ≤ L - 2 := next_fdist_le_sub_two hmax hconn hdisj hnext
  have hpx : 2 ≤ pos a x := hx.2.1
  have hpxd : pos a x + 2 ≤ pos a b := hx.2.2
  have hpos_u1 : pos a (cSucc a) = 1 := by simpa [pos] using pos_cSucc_self hL a
  have hL7 : 7 ≤ L := by
    have hdlt : fdist a b < L := fdist_lt a b
    have hdpos : 5 ≤ fdist a b := by simpa [pos] using hd
    omega
  by_cases h2 : pos a x = 2
  · refine ⟨cSucc x, ?_, ?_⟩
    · have hlt : pos a x + 1 < L := by omega
      have hsucc : pos a (cSucc x) = pos a x + 1 := pos_cSucc_of_lt hL hlt
      have hpos3 : pos a (cSucc x) = 3 := by rw [hsucc, h2]
      apply InInner.of_fdist_bounds
      · have hp : fdist a (cSucc x) = 3 := by simpa [pos] using hpos3
        omega
      · have hp : fdist a (cSucc x) = 3 := by simpa [pos] using hpos3
        have hd' : 5 ≤ fdist a b := by simpa [pos] using hd
        omega
    · intro hEq
      have hp := congrArg (pos a) hEq
      have hlt : pos a x + 1 < L := by omega
      have hsucc : pos a (cSucc x) = pos a x + 1 := pos_cSucc_of_lt hL hlt
      rw [hsucc] at hp
      rw [h2] at hp
      omega
  · refine ⟨cSucc (cSucc a), ?_, ?_⟩
    · have hlt1 : pos a (cSucc a) + 1 < L := by omega
      have hpos2 : pos a (cSucc (cSucc a)) = 2 := by
        rw [pos_cSucc_of_lt hL hlt1, hpos_u1]
      apply InInner.of_fdist_bounds
      · have hp : fdist a (cSucc (cSucc a)) = 2 := by simpa [pos] using hpos2
        omega
      · have hp : fdist a (cSucc (cSucc a)) = 2 := by simpa [pos] using hpos2
        have hd' : 5 ≤ fdist a b := by simpa [pos] using hd
        omega
    · intro hEq
      have hp := congrArg (pos a) hEq
      have hlt1 : pos a (cSucc a) + 1 < L := by omega
      have hpos2 : pos a (cSucc (cSucc a)) = 2 := by
        rw [pos_cSucc_of_lt hL hlt1, hpos_u1]
      rw [hpos2] at hp
      exact h2 hp.symm

/-! ## Membership of arc endpoints in reverse/non-reverse tails -/

lemma arc_end_mem_tail {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x y : V} (A : Arc G cyc H x y) (hne : x ≠ y) :
    y ∈ A.p.support.tail := by
  rw [mem_tail_iff_of_isPath A.isPath]
  exact ⟨Walk.end_mem_support A.p, hne.symm⟩

lemma arc_reverse_start_mem_tail {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y : V} (A : Arc G cyc H x y) (hne : x ≠ y) :
    x ∈ A.p.reverse.support.tail := by
  rw [mem_tail_iff_of_isPath A.isPath.reverse]
  refine ⟨?_, hne⟩
  simp

/-- A path from `w_1 = cyc (cPred b)` to a strict interior vertex, visiting all
vertices of the closed segment `C[u_1,w_1]`; its tail is exactly positions
`1, …, d-2`. -/
lemma exists_shell_w1_to_inner {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {x : Fin L} (hx : InInner a b x) :
    ∃ W : G.Walk (cyc (cPred b)) (cyc x),
      W.IsPath ∧ (∀ z ∈ W.support, z ∉ H) ∧
        (∀ t : Fin L, cyc t ∈ W.support.tail ↔
          1 ≤ pos a t ∧ pos a t < pos a (cPred b)) := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hu1_pos : pos a (cSucc a) = 1 := by simpa [pos] using pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 := by
    simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hx2 : 2 ≤ pos a x := hx.2.1
  have hx3 : pos a x + 2 ≤ pos a b := hx.2.2
  have hd4 : 4 ≤ pos a b := by omega
  have hu1x : cSucc a ≠ x := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hu1_pos] at hp
    omega
  have hxu1 : x ≠ cSucc a := hu1x.symm
  have hw1u1 : cPred b ≠ cSucc a := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hw1_pos, hu1_pos] at hp
    omega
  have hw1x : cPred b ≠ x := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hw1_pos] at hp
    omega
  by_cases hd_eq4 : pos a b = 4
  · -- `d = 4`: use the arc `B0` backwards, then the edge `u_1 - x`.
    have hpx : pos a x = 2 := by omega
    have hw1_3 : pos a (cPred b) = 3 := by rw [hw1_pos, hd_eq4]
    let E : Arc G cyc H (cyc (cSucc a)) (cyc x) :=
      Arc.of_adj (adj_u1_inner hmax hconn hdisj hnext halpha B0 hx)
    have hEtail : ∀ z, z ∈ E.p.support.tail ↔ z = cyc x := by
      intro z
      simp [E, Arc.of_adj]
    let W : G.Walk (cyc (cPred b)) (cyc x) := B0.symm.p.append E.p
    have hdisjT : B0.symm.p.support.tail.Disjoint E.p.support.tail := by
      rw [List.disjoint_left]
      intro z hzB hzE
      have hzx : z = cyc x := (hEtail z).mp hzE
      have hC : Cmem cyc z := by rw [hzx]; exact ⟨x, rfl⟩
      have hze := arc_Cmem_of_mem_tail B0.symm ⟨cSucc a, rfl⟩ hzB hC
      have hEq : x = cSucc a := hcyc (hzx.symm.trans hze)
      have hp := congrArg (pos a) hEq
      rw [hpx, hu1_pos] at hp
      omega
    have hstart : cyc (cPred b) ∉ E.p.support.tail := by
      intro hm
      have hzx : cyc (cPred b) = cyc x := (hEtail _).mp hm
      have hEq : cPred b = x := hcyc hzx
      have hp := congrArg (pos a) hEq
      rw [hw1_3, hpx] at hp
      omega
    have hWpath : W.IsPath :=
      isPath_append_of_tail_disjoint B0.symm.isPath E.isPath hstart hdisjT
    have hnoH : ∀ z ∈ W.support, z ∉ H := by
      intro z hz hzH
      rw [Walk.support_append, List.mem_append] at hz
      rcases hz with hz1 | hz2
      · rcases B0.symm.mem_support hz1 with h | h | hint
        · rw [h] at hzH
          exact hdisj (cyc (cPred b)) hzH (cPred b) rfl
        · rw [h] at hzH
          exact hdisj (cyc (cSucc a)) hzH (cSucc a) rfl
        · exact hint.2 hzH
      · have hz2S : z ∈ E.p.support := List.mem_of_mem_tail hz2
        rcases E.mem_support hz2S with h | h | hint
        · rw [h] at hzH
          exact hdisj (cyc (cSucc a)) hzH (cSucc a) rfl
        · rw [h] at hzH
          exact hdisj (cyc x) hzH x rfl
        · exact hint.2 hzH
    refine ⟨W, hWpath, hnoH, ?_⟩
    · intro t
      constructor
      · intro hm
        have hm' := hm
        dsimp only [W] at hm'
        rw [support_tail_append_walk] at hm'
        rcases List.mem_append.mp hm' with h1 | h2
        · have hC : Cmem cyc (cyc t) := ⟨t, rfl⟩
          have hte := arc_Cmem_of_mem_tail B0.symm ⟨cSucc a, rfl⟩ h1 hC
          have ht : t = cSucc a := hcyc hte
          rw [ht, hu1_pos, hw1_3]
          omega
        · have hzt : cyc t = cyc x := (hEtail _).mp h2
          have ht : t = x := hcyc hzt
          rw [ht, hpx, hw1_3]
          omega
      · intro hpos
        have hp1 : 1 ≤ pos a t := hpos.1
        have hp2 : pos a t < pos a (cPred b) := hpos.2
        rw [hw1_3] at hp2
        have hcases : pos a t = 1 ∨ pos a t = 2 := by omega
        dsimp only [W]
        rw [support_tail_append_walk, List.mem_append]
        rcases hcases with hp | hp
        · left
          have htu : t = cSucc a := by
            apply pos_injective a
            rw [hp, hu1_pos]
          subst t
          exact arc_end_mem_tail B0.symm (fun h => hw1u1 (hcyc h))
        · right
          have htx : t = x := by
            apply pos_injective a
            rw [hp, hpx]
          subst t
          exact (hEtail _).mpr rfl
  · -- `d ≥ 5`: visit all inner vertices other than `x`, then `u_1`, then `x`.
    have hd5 : 5 ≤ pos a b := by omega
    obtain ⟨y, hy_in, hy_ne⟩ :=
      exists_other_inner_of_five_le hmax hconn hdisj hnext hx hd5
    let S : Finset (Fin L) := Finset.univ.filter (fun t => InInner a b t ∧ t ≠ x)
    have hmemS : ∀ t, t ∈ S.toList ↔ InInner a b t ∧ t ≠ x := by
      intro t
      simp [S]
    have hSne : S.Nonempty := by
      refine ⟨y, ?_⟩
      simp [S, hy_in, hy_ne]
    have hSlist_ne : S.toList ≠ [] := Finset.Nonempty.toList_ne_nil hSne
    obtain ⟨s, ts, hSts⟩ := List.exists_cons_of_ne_nil hSlist_ne
    have hs_in : InInner a b s := ((hmemS s).mp (by rw [hSts]; exact List.mem_cons_self)).1
    have hts_in : ∀ t ∈ ts, InInner a b t := by
      intro t ht
      have hm : t ∈ S.toList := by rw [hSts]; exact List.mem_cons_of_mem _ ht
      exact ((hmemS t).mp hm).1
    have hts_ne_x : ∀ t ∈ ts, t ≠ x := by
      intro t ht
      have hm : t ∈ S.toList := by rw [hSts]; exact List.mem_cons_of_mem _ ht
      exact ((hmemS t).mp hm).2
    have hnd_ts : (s :: ts).Nodup := by
      rw [← hSts]
      exact Finset.nodup_toList S
    have hadj0 := adjList_w1_to_inner_to_u1_x hmax hconn hdisj hnext halpha B0
      s hs_in ts x hx hnd_ts hts_in
    have hadj : AdjList G (cyc (cPred b))
        (((S.toList) ++ [cSucc a, x]).map cyc) := by
      rw [hSts]
      exact hadj0
    let pre : List V := (S.toList ++ [cSucc a]).map cyc
    have hadj' : AdjList G (cyc (cPred b)) (pre ++ [cyc x]) := by
      dsimp only [pre]
      have hEq : (S.toList ++ [cSucc a]).map cyc ++ [cyc x] =
          ((S.toList ++ [cSucc a, x]).map cyc) := by
        simp [List.map_append, List.append_assoc]
      rw [hEq]
      exact hadj
    have hnotS_w1 : cPred b ∉ S.toList := by
      intro hm
      have hin := ((hmemS _).mp hm).1
      have hfdw : fdist a (cPred b) = fdist a b - 1 := by simpa [pos] using hw1_pos
      have h1 := hin.2.2
      omega
    have hnotS_u1 : cSucc a ∉ S.toList := by
      intro hm
      have hin := ((hmemS _).mp hm).1
      have hfdu : fdist a (cSucc a) = 1 := by simpa [pos] using hu1_pos
      have h1 := hin.2.1
      omega
    have hnotS_x : x ∉ S.toList := by
      intro hm
      exact ((hmemS x).mp hm).2 rfl
    have hnd_u1x : [cSucc a, x].Nodup := by
      simp [List.nodup_cons, hu1x]
    have hnd_append : (S.toList ++ [cSucc a, x]).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.nodup_toList S, hnd_u1x, ?_⟩
      intro u hu v hv huv
      rcases List.mem_cons.mp hv with hv1 | hvx
      · rw [huv, hv1] at hu
        exact hnotS_u1 hu
      · have hvx' : v = x := by simpa using hvx
        rw [huv, hvx'] at hu
        exact hnotS_x hu
    have hnd_Fin : (cPred b :: (S.toList ++ [cSucc a, x])).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, hnd_append⟩
      intro hm
      rcases List.mem_append.mp hm with hmS | hmux
      · exact hnotS_w1 hmS
      · rcases List.mem_cons.mp hmux with h1 | h2
        · exact hw1u1 h1
        · have hx' : cPred b = x := by simpa using h2
          exact hw1x hx'
    have hndV : (cyc (cPred b) :: (pre ++ [cyc x])).Nodup := by
      have hEq : cyc (cPred b) :: (pre ++ [cyc x]) =
          (cPred b :: (S.toList ++ [cSucc a, x])).map cyc := by
        dsimp only [pre]
        rw [List.map_cons, List.map_append, List.map_append]
        simp
      rw [hEq]
      exact List.Nodup.map hcyc hnd_Fin
    obtain ⟨W, hWpath, hWsup⟩ :=
      exists_path_of_adjList_to_last pre hadj' hndV
    have hWsup' : W.support =
        (cPred b :: (S.toList ++ [cSucc a, x])).map cyc := by
      rw [hWsup]
      dsimp only [pre]
      rw [List.map_cons, List.map_append, List.map_append]
      simp
    have hmem_sup : ∀ t : Fin L, cyc t ∈ W.support ↔
        t = cPred b ∨ (InInner a b t ∧ t ≠ x) ∨ t = cSucc a ∨ t = x := by
      intro t
      rw [hWsup', List.mem_map_of_injective hcyc]
      simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
        or_false, hmemS]
    have hnoH : ∀ z ∈ W.support, z ∉ H := by
      intro z hz hzH
      rw [hWsup'] at hz
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact hdisj (cyc k) hzH k rfl
    refine ⟨W, hWpath, hnoH, ?_⟩
    intro t
    constructor
    · intro hm
      rw [mem_tail_iff_of_isPath hWpath] at hm
      obtain ⟨hSup, hne⟩ := hm
      have hcases := (hmem_sup t).mp hSup
      rcases hcases with hA | h23
      · exfalso
        exact hne (congrArg cyc hA)
      rcases h23 with hB | h34
      · have h2 : 2 ≤ pos a t := hB.1.2.1
        have h3 : pos a t + 2 ≤ pos a b := hB.1.2.2
        have hw : pos a (cPred b) = pos a b - 1 := hw1_pos
        omega
      rcases h34 with hC | hD
      · have hpu : pos a t = 1 := by rw [hC, hu1_pos]
        have hw : pos a (cPred b) = pos a b - 1 := hw1_pos
        omega
      · have h2 : 2 ≤ pos a t := by rw [hD]; exact hx2
        have h3 : pos a t + 2 ≤ pos a b := by rw [hD]; exact hx3
        omega
    · intro hpos
      have hp1 : 1 ≤ pos a t := hpos.1
      have hp2 : pos a t < pos a (cPred b) := hpos.2
      have hw : pos a (cPred b) = pos a b - 1 := hw1_pos
      rw [mem_tail_iff_of_isPath hWpath]
      refine ⟨?_, ?_⟩
      · rw [hmem_sup t]
        by_cases hpt : pos a t = 1
        · exact Or.inr (Or.inr (Or.inl (by
            apply pos_injective a
            rw [hpt, hu1_pos])))
        · by_cases htx : t = x
          · exact Or.inr (Or.inr (Or.inr htx))
          · refine Or.inr (Or.inl ⟨?_, htx⟩)
            apply InInner.of_fdist_bounds
            · have hp : fdist a t = pos a t := rfl
              omega
            · have hp : fdist a t = pos a t := rfl
              have hpb : fdist a b = pos a b := rfl
              omega
      · intro ht_w1
        have ht_eq : t = cPred b := hcyc ht_w1
        have hpw : pos a t = pos a (cPred b) := by rw [ht_eq]
        omega

/-! ## Spanning chains and support helpers -/

lemma mem_chain_cons_tails_iff {G : SimpleGraph V} {a b c : V}
    (w : G.Walk a b) (rest : Chain V G b c) {z : V} :
    z ∈ (Chain.cons w rest).tails.flatten ↔
      z ∈ w.support.tail ∨ z ∈ rest.tails.flatten := by
  simp [Chain.tails]

/-- A `Chain` whose concatenated tail covers every cycle vertex and contains no
vertex of `H` gives the spanning-path contradiction. -/
lemma false_of_spanning_chain {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {s t : Fin L} (hs : AttIdx G cyc H s) (ht : AttIdx G cyc H t) (hst : s ≠ t)
    (C : Chain V G (cyc s) (cyc t))
    (hAll : C.AllPath) (hPair : C.PairTail)
    (hsnot : cyc s ∉ C.tails.flatten)
    (hcover : ∀ i : Fin L, cyc i = cyc s ∨ cyc i ∈ C.tails.flatten)
    (hnoH : ∀ z, z = cyc s ∨ z ∈ C.tails.flatten → z ∉ H) : False := by
  have hWpath : C.toWalk.IsPath :=
    Chain.toWalk_isPath_of_pairTail C hAll hPair hsnot
  apply false_of_spanning_path hmax hconn hdisj hs ht hst C.toWalk hWpath
  · intro i
    rcases hcover i with h | h
    · rw [h]
      exact Walk.start_mem_support C.toWalk
    · apply List.mem_of_mem_tail
      rw [C.support_tail_toWalk]
      exact h
  · intro z hz hzH
    rw [← Walk.cons_tail_support C.toWalk, C.support_tail_toWalk] at hz
    rcases List.mem_cons.mp hz with hhead | htail
    · exact hnoH z (Or.inl hhead) hzH
    · exact hnoH z (Or.inr htail) hzH

lemma cycSegWalk_support_not_mem_H {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hc : IsCycleEmb G L cyc) (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (i j : Fin L) :
    ∀ z ∈ (cycSegWalk hc i j).support, z ∉ H := by
  intro z hz hzH
  obtain ⟨k, hk⟩ := cycSegWalk_mem_Cmem hc i j hz
  exact hdisj z hzH k hk.symm

lemma arc_support_not_mem_H_of_cycle_endpoints {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {x y : V}
    (A : Arc G cyc H x y) (hxC : Cmem cyc x) (hyC : Cmem cyc y)
    (hdisj : ∀ z ∈ H, ∀ i : Fin L, z ≠ cyc i) :
    ∀ z ∈ A.p.support, z ∉ H := by
  intro z hz hzH
  rcases A.mem_support hz with rfl | rfl | hint
  · obtain ⟨i, hi⟩ := hxC
    exact hdisj z hzH i hi.symm
  · obtain ⟨i, hi⟩ := hyC
    exact hdisj z hzH i hi.symm
  · exact hint.2 hzH

lemma walk_support_not_mem_H_of_all_Cmem {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v : V} {w : G.Walk u v}
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hw : ∀ z ∈ w.support, Cmem cyc z) :
    ∀ z ∈ w.support, z ∉ H := by
  intro z hz hzH
  obtain ⟨k, hk⟩ := hw z hz
  exact hdisj z hzH k hk.symm

/-! ## Tail-disjointness wrappers for arcs -/

lemma arc_tail_disjoint_of_USucc_starts {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {p q : Fin L} (hpq : p ≠ q) (hp : AttIdx G cyc H p) (hq : AttIdx G cyc H q)
    {y1 y2 : V} (hy1C : Cmem cyc y1) (hy2C : Cmem cyc y2) (hne : y1 ≠ y2)
    (A : Arc G cyc H (cyc (cSucc p)) y1) (B : Arc G cyc H (cyc (cSucc q)) y2) :
    A.p.support.tail.Disjoint B.p.support.tail := by
  refine arc_tail_disjoint_of_no_share_interior A B hy1C hy2C hne ?_
  intro z hzA hzxA hzyA hzB hzxB hzyB
  exact shared_interior_false_of_USucc_starts hmax hconn hdisj hpq hp hq
    A B hzA hzxA hzyA hzB hzxB hzyB

lemma arc_tail_disjoint_of_WPred_ends {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {p q : Fin L} (hpq : p ≠ q) (hp : AttIdx G cyc H p) (hq : AttIdx G cyc H q)
    {x1 x2 : V} (hx1C : Cmem cyc x1) (hx2C : Cmem cyc x2) (hne : x1 ≠ x2)
    (A : Arc G cyc H x1 (cyc (cPred p))) (B : Arc G cyc H x2 (cyc (cPred q))) :
    A.p.support.tail.Disjoint B.p.support.tail := by
  refine arc_tail_disjoint_of_no_share_interior A B
    ⟨cPred p, rfl⟩ ⟨cPred q, rfl⟩ ?_ ?_
  · intro h
    exact hpq (cPred_injective' (hmax.1.2.1 h))
  · intro z hzA hzxA hzyA hzB hzxB hzyB
    exact shared_interior_false_of_WPred_ends hmax hconn hdisj hpq hp hq
      A B hzA hzxA hzyA hzB hzxB hzyB

lemma arc_tail_disjoint_of_consec_starts {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    {i : Fin L} {y1 y2 : V} (hy1C : Cmem cyc y1) (hy2C : Cmem cyc y2)
    (hne : y1 ≠ y2)
    (A : Arc G cyc H (cyc i) y1) (B : Arc G cyc H (cyc (cSucc i)) y2) :
    A.p.support.tail.Disjoint B.p.support.tail := by
  refine arc_tail_disjoint_of_no_share_interior A B hy1C hy2C hne ?_
  intro z hzA hzxA hzyA hzB hzxB hzyB
  exact shared_interior_false_of_consec_starts hmax A B hzA hzxA hzyA hzB hzxB hzyB

lemma arc_tail_disjoint_of_consec_ends {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    {i : Fin L} {x1 x2 : V} (hx1C : Cmem cyc x1) (hx2C : Cmem cyc x2)
    (hx1_ne : x1 ≠ cyc (cSucc i)) (hx2_ne : x2 ≠ cyc i) (hne : x1 ≠ x2)
    (A : Arc G cyc H x1 (cyc i)) (B : Arc G cyc H x2 (cyc (cSucc i))) :
    A.p.support.tail.Disjoint B.p.support.tail := by
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hyne : cyc i ≠ cyc (cSucc i) := by
    intro h
    exact cSucc_ne_self hL i (hcyc h).symm
  refine arc_tail_disjoint_of_no_share_interior A B ⟨i, rfl⟩ ⟨cSucc i, rfl⟩ hyne ?_
  intro z hzA hzxA hzyA hzB hzxB hzyB
  exact shared_interior_false_of_consec_ends hmax A B hx1_ne hx2_ne
    hzA hzxA hzyA hzB hzxB hzyB

lemma arc_reverse_tail_disjoint_of_consec_starts {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    {i : Fin L} {y1 y2 : V} (hx1C : Cmem cyc (cyc i))
    (hy1C : Cmem cyc y1) (hy2C : Cmem cyc y2) (hne : cyc i ≠ y2)
    (A : Arc G cyc H (cyc i) y1) (B : Arc G cyc H (cyc (cSucc i)) y2) :
    A.p.reverse.support.tail.Disjoint B.p.support.tail := by
  refine arc_reverse_tail_disjoint_of_no_share_interior A B hx1C hy1C hy2C hne ?_
  intro z hzA hzxA hzyA hzB hzxB hzyB
  exact shared_interior_false_of_consec_starts hmax A B hzA hzxA hzyA hzB hzxB hzyB

lemma arc_reverse_tail_disjoint_of_consec_ends {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    {i : Fin L} {x1 x2 : V} (hx1C : Cmem cyc x1) (hx2C : Cmem cyc x2)
    (hx1_ne : x1 ≠ cyc (cSucc i)) (hx2_ne : x2 ≠ cyc i) (hne : x1 ≠ x2)
    (A : Arc G cyc H x1 (cyc i)) (B : Arc G cyc H x2 (cyc (cSucc i))) :
    A.p.reverse.support.tail.Disjoint B.p.support.tail := by
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hyne : cyc i ≠ cyc (cSucc i) := by
    intro h
    exact cSucc_ne_self hL i (hcyc h).symm
  refine arc_reverse_tail_disjoint_of_no_share_interior A B hx1C ⟨i, rfl⟩
    ⟨cSucc i, rfl⟩ hx1_ne ?_
  intro z hzA hzxA hzyA hzB hzxB hzyB
  exact shared_interior_false_of_consec_ends hmax A B hx1_ne hx2_ne
    hzA hzxA hzyA hzB hzxB hzyB

lemma arc_reverse_tail_disjoint_of_USucc_starts {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {p q : Fin L} (hpq : p ≠ q) (hp : AttIdx G cyc H p) (hq : AttIdx G cyc H q)
    {y1 y2 : V} (hx1C : Cmem cyc (cyc (cSucc p)))
    (hy1C : Cmem cyc y1) (hy2C : Cmem cyc y2) (hne : cyc (cSucc p) ≠ y2)
    (A : Arc G cyc H (cyc (cSucc p)) y1) (B : Arc G cyc H (cyc (cSucc q)) y2) :
    A.p.reverse.support.tail.Disjoint B.p.support.tail := by
  refine arc_reverse_tail_disjoint_of_no_share_interior A B hx1C hy1C hy2C hne ?_
  intro z hzA hzxA hzyA hzB hzxB hzyB
  exact shared_interior_false_of_USucc_starts hmax hconn hdisj hpq hp hq
    A B hzA hzxA hzyA hzB hzxB hzyB

lemma arc_reverse_tail_disjoint_of_WPred_ends {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {p q : Fin L} (hpq : p ≠ q) (hp : AttIdx G cyc H p) (hq : AttIdx G cyc H q)
    {x1 x2 : V} (hx1C : Cmem cyc x1) (hx2C : Cmem cyc x2)
    (hx1_ne : x1 ≠ cyc (cPred q))
    (A : Arc G cyc H x1 (cyc (cPred p))) (B : Arc G cyc H x2 (cyc (cPred q))) :
    A.p.reverse.support.tail.Disjoint B.p.support.tail := by
  have hyne : cyc (cPred p) ≠ cyc (cPred q) := by
    intro h
    exact hpq (cPred_injective' (hmax.1.2.1 h))
  refine arc_reverse_tail_disjoint_of_no_share_interior A B hx1C ⟨cPred p, rfl⟩
    ⟨cPred q, rfl⟩ hx1_ne ?_
  intro z hzA hzxA hzyA hzB hzxB hzyB
  exact shared_interior_false_of_WPred_ends hmax hconn hdisj hpq hp hq
    A B hzA hzxA hzyA hzB hzxB hzyB

/-- Add one final `x` after an inner-vertex list ending at `w_1`. -/
lemma adjList_from_inner_to_w1_x {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (s : Fin L) (hs : InInner a b s) (x : Fin L) (hx : InInner a b x) :
    ∀ (l : List (Fin L)), (s :: l).Nodup → (∀ t ∈ l, InInner a b t) →
      AdjList G (cyc s) ((l ++ [cPred b, x]).map cyc) := by
  intro l
  revert s
  induction l with
  | nil =>
      intro s hs _ _
      have hEq : ([] ++ [cPred b, x]).map cyc = cyc (cPred b) :: [cyc x] := rfl
      rw [hEq]
      exact AdjList.cons (adj_inner_w1 hmax hconn hdisj hnext halpha B0 hs)
        (AdjList.cons (adj_w1_inner hmax hconn hdisj hnext halpha B0 hx)
          (AdjList.nil _))
  | cons t ts ih =>
      intro s hs hnd hl
      have hnd' := List.nodup_cons.mp hnd
      have hst : s ≠ t := by
        intro hEq
        apply hnd'.1
        rw [hEq]
        exact List.mem_cons_self ..
      have ht : InInner a b t := hl t (by simp)
      have htail : (∀ u ∈ ts, InInner a b u) := by
        intro u hu
        exact hl u (by simp [hu])
      have hadj : G.Adj (cyc s) (cyc t) :=
        adj_inner_inner hmax hconn hdisj hnext halpha B0 hs ht hst
      have hrec := ih t ht hnd'.2 htail
      simpa only [List.cons_append, List.map_cons] using AdjList.cons hadj hrec

/-- Prepending `u_1` to an inner-to-`w_1`-to-`x` adjacency list. -/
lemma adjList_u1_to_inner_to_w1_x {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (s : Fin L) (hs : InInner a b s) (x : Fin L) (hx : InInner a b x) :
    ∀ (l : List (Fin L)), (s :: l).Nodup → (∀ t ∈ l, InInner a b t) →
      AdjList G (cyc (cSucc a)) ((s :: l ++ [cPred b, x]).map cyc) := by
  intro l hnd hl
  have hadj : G.Adj (cyc (cSucc a)) (cyc s) :=
    adj_u1_inner hmax hconn hdisj hnext halpha B0 hs
  have hrec := adjList_from_inner_to_w1_x hmax hconn hdisj hnext halpha B0 s hs x hx l hnd hl
  simpa only [List.cons_append, List.map_cons] using AdjList.cons hadj hrec

/-! ## Explicit chains of four, five, and six walk pieces -/

lemma chain4_pairTail {G : SimpleGraph V} {a b c d e : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d) (w4 : G.Walk d e)
    (h12 : w1.support.tail.Disjoint w2.support.tail)
    (h13 : w1.support.tail.Disjoint w3.support.tail)
    (h14 : w1.support.tail.Disjoint w4.support.tail)
    (h23 : w2.support.tail.Disjoint w3.support.tail)
    (h24 : w2.support.tail.Disjoint w4.support.tail)
    (h34 : w3.support.tail.Disjoint w4.support.tail) :
    (Chain.cons w1 (Chain.cons w2 (Chain.cons w3 (Chain.cons w4 (Chain.nil (G := G) e))))).PairTail := by
  have h4 : ∀ t ∈ (Chain.nil (G := G) e).tails, w4.support.tail.Disjoint t := by
    intro t ht
    simp [Chain.tails] at ht
  have h3 : ∀ t ∈ (Chain.cons w4 (Chain.nil (G := G) e)).tails,
      w3.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h34
    · simp at ht
  have h2 : ∀ t ∈ (Chain.cons w3 (Chain.cons w4 (Chain.nil (G := G) e))).tails,
      w2.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h23
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h24
    · simp at ht
  have h1 : ∀ t ∈ (Chain.cons w2 (Chain.cons w3 (Chain.cons w4 (Chain.nil (G := G) e)))).tails,
      w1.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h12
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h13
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h14
    · simp at ht
  exact ⟨⟨⟨⟨trivial, h4⟩, h3⟩, h2⟩, h1⟩

lemma chain5_pairTail {G : SimpleGraph V} {a b c d e f : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d) (w4 : G.Walk d e)
    (w5 : G.Walk e f)
    (h12 : w1.support.tail.Disjoint w2.support.tail)
    (h13 : w1.support.tail.Disjoint w3.support.tail)
    (h14 : w1.support.tail.Disjoint w4.support.tail)
    (h15 : w1.support.tail.Disjoint w5.support.tail)
    (h23 : w2.support.tail.Disjoint w3.support.tail)
    (h24 : w2.support.tail.Disjoint w4.support.tail)
    (h25 : w2.support.tail.Disjoint w5.support.tail)
    (h34 : w3.support.tail.Disjoint w4.support.tail)
    (h35 : w3.support.tail.Disjoint w5.support.tail)
    (h45 : w4.support.tail.Disjoint w5.support.tail) :
    (Chain.cons w1 (Chain.cons w2 (Chain.cons w3 (Chain.cons w4
      (Chain.cons w5 (Chain.nil (G := G) f)))))).PairTail := by
  have h5 : ∀ t ∈ (Chain.nil (G := G) f).tails, w5.support.tail.Disjoint t := by
    intro t ht
    simp [Chain.tails] at ht
  have h4 : ∀ t ∈ (Chain.cons w5 (Chain.nil (G := G) f)).tails,
      w4.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h45
    · simp at ht
  have h3 : ∀ t ∈ (Chain.cons w4 (Chain.cons w5 (Chain.nil (G := G) f))).tails,
      w3.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h34
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h35
    · simp at ht
  have h2 : ∀ t ∈ (Chain.cons w3 (Chain.cons w4 (Chain.cons w5 (Chain.nil (G := G) f)))).tails,
      w2.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h23
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h24
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h25
    · simp at ht
  have h1 : ∀ t ∈ (Chain.cons w2 (Chain.cons w3 (Chain.cons w4
      (Chain.cons w5 (Chain.nil (G := G) f))))).tails, w1.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h12
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h13
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h14
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h15
    · simp at ht
  exact ⟨⟨⟨⟨⟨trivial, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩

lemma chain6_pairTail {G : SimpleGraph V} {a b c d e f g : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d) (w4 : G.Walk d e)
    (w5 : G.Walk e f) (w6 : G.Walk f g)
    (h12 : w1.support.tail.Disjoint w2.support.tail)
    (h13 : w1.support.tail.Disjoint w3.support.tail)
    (h14 : w1.support.tail.Disjoint w4.support.tail)
    (h15 : w1.support.tail.Disjoint w5.support.tail)
    (h16 : w1.support.tail.Disjoint w6.support.tail)
    (h23 : w2.support.tail.Disjoint w3.support.tail)
    (h24 : w2.support.tail.Disjoint w4.support.tail)
    (h25 : w2.support.tail.Disjoint w5.support.tail)
    (h26 : w2.support.tail.Disjoint w6.support.tail)
    (h34 : w3.support.tail.Disjoint w4.support.tail)
    (h35 : w3.support.tail.Disjoint w5.support.tail)
    (h36 : w3.support.tail.Disjoint w6.support.tail)
    (h45 : w4.support.tail.Disjoint w5.support.tail)
    (h46 : w4.support.tail.Disjoint w6.support.tail)
    (h56 : w5.support.tail.Disjoint w6.support.tail) :
    (Chain.cons w1 (Chain.cons w2 (Chain.cons w3 (Chain.cons w4
      (Chain.cons w5 (Chain.cons w6 (Chain.nil (G := G) g))))))).PairTail := by
  have h6 : ∀ t ∈ (Chain.nil (G := G) g).tails, w6.support.tail.Disjoint t := by
    intro t ht
    simp [Chain.tails] at ht
  have h5 : ∀ t ∈ (Chain.cons w6 (Chain.nil (G := G) g)).tails,
      w5.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h56
    · simp at ht
  have h4 : ∀ t ∈ (Chain.cons w5 (Chain.cons w6 (Chain.nil (G := G) g))).tails,
      w4.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h45
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h46
    · simp at ht
  have h3 : ∀ t ∈ (Chain.cons w4 (Chain.cons w5 (Chain.cons w6 (Chain.nil (G := G) g)))).tails,
      w3.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h34
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h35
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h36
    · simp at ht
  have h2 : ∀ t ∈ (Chain.cons w3 (Chain.cons w4 (Chain.cons w5
      (Chain.cons w6 (Chain.nil (G := G) g))))).tails, w2.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h23
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h24
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h25
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h26
    · simp at ht
  have h1 : ∀ t ∈ (Chain.cons w2 (Chain.cons w3 (Chain.cons w4 (Chain.cons w5
      (Chain.cons w6 (Chain.nil (G := G) g)))))).tails, w1.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h12
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h13
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h14
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h15
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h16
    · simp at ht
  exact ⟨⟨⟨⟨⟨⟨trivial, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩

lemma mem_tails4_iff {G : SimpleGraph V} {a b c d e : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d) (w4 : G.Walk d e)
    {z : V} :
    z ∈ (Chain.cons w1 (Chain.cons w2 (Chain.cons w3
      (Chain.cons w4 (Chain.nil (G := G) e))))).tails.flatten ↔
      z ∈ w1.support.tail ∨ z ∈ w2.support.tail ∨
        z ∈ w3.support.tail ∨ z ∈ w4.support.tail := by
  simp [Chain.tails]

lemma mem_tails5_iff {G : SimpleGraph V} {a b c d e f : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d) (w4 : G.Walk d e)
    (w5 : G.Walk e f) {z : V} :
    z ∈ (Chain.cons w1 (Chain.cons w2 (Chain.cons w3 (Chain.cons w4
      (Chain.cons w5 (Chain.nil (G := G) f)))))).tails.flatten ↔
      z ∈ w1.support.tail ∨ z ∈ w2.support.tail ∨
        z ∈ w3.support.tail ∨ z ∈ w4.support.tail ∨ z ∈ w5.support.tail := by
  simp [Chain.tails]

lemma mem_tails6_iff {G : SimpleGraph V} {a b c d e f g : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d) (w4 : G.Walk d e)
    (w5 : G.Walk e f) (w6 : G.Walk f g) {z : V} :
    z ∈ (Chain.cons w1 (Chain.cons w2 (Chain.cons w3 (Chain.cons w4
      (Chain.cons w5 (Chain.cons w6 (Chain.nil (G := G) g))))))).tails.flatten ↔
      z ∈ w1.support.tail ∨ z ∈ w2.support.tail ∨
        z ∈ w3.support.tail ∨ z ∈ w4.support.tail ∨
        z ∈ w5.support.tail ∨ z ∈ w6.support.tail := by
  simp [Chain.tails]

lemma exists_path_cyc_to_last {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hcyc : Function.Injective cyc) {start last : Fin L} (pre : List (Fin L))
    (hadj : AdjList G (cyc start) ((pre ++ [last]).map cyc))
    (hnd : (start :: (pre ++ [last])).Nodup) :
    ∃ W : G.Walk (cyc start) (cyc last), W.IsPath ∧
      W.support = cyc start :: ((pre ++ [last]).map cyc) := by
  let preV : List V := pre.map cyc
  have hadj' : AdjList G (cyc start) (preV ++ [cyc last]) := by
    dsimp [preV]
    have hEq : pre.map cyc ++ [cyc last] = (pre ++ [last]).map cyc := by simp
    rw [hEq]
    exact hadj
  have hnd' : (cyc start :: (preV ++ [cyc last])).Nodup := by
    dsimp [preV]
    have hEq : cyc start :: (pre.map cyc ++ [cyc last]) =
        (start :: (pre ++ [last])).map cyc := by simp
    rw [hEq]
    exact List.Nodup.map hcyc hnd
  obtain ⟨W, hWp, hWs⟩ := exists_path_of_adjList_to_last preV hadj' hnd'
  refine ⟨W, hWp, ?_⟩
  rw [hWs]
  dsimp [preV]
  simp

/-- Path along all strict interior vertices from `w_1` to `u_1` (for `d ≥ 4`). -/
lemma exists_shell_w1_all_inner_u1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (hd4 : 4 ≤ pos a b) :
    ∃ W : G.Walk (cyc (cPred b)) (cyc (cSucc a)), W.IsPath ∧
      (∀ z ∈ W.support, Cmem cyc z) ∧
      (∀ z ∈ W.support, z ∉ H) ∧
      ∀ t : Fin L, cyc t ∈ W.support ↔
        t = cPred b ∨ InInner a b t ∨ t = cSucc a := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hu1_pos : pos a (cSucc a) = 1 := by simpa [pos] using pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 := by
    simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hw1u1 : cPred b ≠ cSucc a := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hw1_pos, hu1_pos] at hp
    omega
  obtain ⟨y, hy⟩ := exists_inner_of_four_le hmax hconn hdisj hnext hd4
  let S : Finset (Fin L) := Finset.univ.filter (fun t => InInner a b t)
  have hmemS : ∀ t, t ∈ S.toList ↔ InInner a b t := by
    intro t
    simp [S]
  have hSne : S.Nonempty := by
    refine ⟨y, ?_⟩
    simp [S, hy]
  have hSlist_ne : S.toList ≠ [] := Finset.Nonempty.toList_ne_nil hSne
  obtain ⟨s, ts, hSts⟩ := List.exists_cons_of_ne_nil hSlist_ne
  have hs_in : InInner a b s := (hmemS s).mp (by rw [hSts]; exact List.mem_cons_self)
  have hts_in : ∀ t ∈ ts, InInner a b t := by
    intro t ht
    have hm : t ∈ S.toList := by rw [hSts]; exact List.mem_cons_of_mem _ ht
    exact (hmemS t).mp hm
  have hnd_ts : (s :: ts).Nodup := by
    rw [← hSts]
    exact Finset.nodup_toList S
  have hadj0 := adjList_w1_to_inner_to_u1 hmax hconn hdisj hnext halpha B0
    s hs_in ts hnd_ts hts_in
  have hadj : AdjList G (cyc (cPred b)) ((S.toList ++ [cSucc a]).map cyc) := by
    rw [hSts]
    exact hadj0
  have hnotS_w1 : cPred b ∉ S.toList := by
    intro hm
    have hin := (hmemS _).mp hm
    have hfdw : fdist a (cPred b) = fdist a b - 1 := by simpa [pos] using hw1_pos
    have h1 := hin.2.2
    omega
  have hnotS_u1 : cSucc a ∉ S.toList := by
    intro hm
    have hin := (hmemS _).mp hm
    have hfdu : fdist a (cSucc a) = 1 := by simpa [pos] using hu1_pos
    have h1 := hin.2.1
    omega
  have hnd_tail : (S.toList ++ [cSucc a]).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList S, by simp, ?_⟩
    intro u hu v hv huv
    rcases List.mem_singleton.mp hv with rfl
    rw [huv] at hu
    exact hnotS_u1 hu
  have hndIdx : (cPred b :: (S.toList ++ [cSucc a])).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd_tail⟩
    intro hm
    rcases List.mem_append.mp hm with hmS | hm1
    · exact hnotS_w1 hmS
    · rcases List.mem_singleton.mp hm1 with hEq
      exact hw1u1 hEq
  obtain ⟨W, hWp, hWsup⟩ :=
    exists_path_cyc_to_last hcyc S.toList hadj hndIdx
  have hlist : W.support = (cPred b :: (S.toList ++ [cSucc a])).map cyc := by
    rw [hWsup]
    simp
  have hCmem : ∀ z ∈ W.support, Cmem cyc z := by
    intro z hz
    rw [hlist] at hz
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
    exact ⟨k, rfl⟩
  have hnoH : ∀ z ∈ W.support, z ∉ H := by
    intro z hz hzH
    have hz' := hCmem z hz
    obtain ⟨k, hk⟩ := hz'
    exact hdisj z hzH k hk.symm
  refine ⟨W, hWp, hCmem, hnoH, ?_⟩
  intro t
  have hmemList : cyc t ∈ W.support ↔ t = cPred b ∨ t ∈ S.toList ∨ t = cSucc a := by
    rw [hWsup, List.mem_cons, hcyc.eq_iff, List.mem_map_of_injective hcyc,
      List.mem_append, List.mem_singleton]
  rw [hmemList]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hmemS t).mp h))
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hmemS t).mpr h))
    · exact Or.inr (Or.inr h)

/-- Path from an interior vertex `x` through all other strict interior vertices to `w_1`. -/
lemma exists_shell_inner_to_w1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {x : Fin L} (hx : InInner a b x) :
    ∃ W : G.Walk (cyc x) (cyc (cPred b)), W.IsPath ∧
      (∀ z ∈ W.support, Cmem cyc z) ∧
      (∀ z ∈ W.support, z ∉ H) ∧
      ∀ t : Fin L, cyc t ∈ W.support ↔
        t = x ∨ InInner a b t ∨ t = cPred b := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hw1x : cPred b ≠ x := by
    intro hEq
    have hp := congrArg (pos a) hEq
    have hw1_pos : pos a (cPred b) = pos a b - 1 := by
      simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
    have hx3 : fdist a x + 2 ≤ fdist a b := hx.2.2
    rw [hw1_pos] at hp
    have hx3' : pos a x + 2 ≤ pos a b := hx3
    omega
  let S : Finset (Fin L) := Finset.univ.filter (fun t => InInner a b t ∧ t ≠ x)
  have hmemS : ∀ t, t ∈ S.toList ↔ InInner a b t ∧ t ≠ x := by
    intro t
    simp [S]
  have hxnotS : x ∉ S.toList := by
    intro hm
    exact ((hmemS x).mp hm).2 rfl
  have hts_in : ∀ t ∈ S.toList, InInner a b t := by
    intro t ht
    exact ((hmemS t).mp ht).1
  have hnd_xS : (x :: S.toList).Nodup := by
    rw [List.nodup_cons]
    exact ⟨hxnotS, Finset.nodup_toList S⟩
  have hadj := adjList_inner_to_w1 hmax hconn hdisj hnext halpha B0
    x hx S.toList hnd_xS hts_in
  have hnotS_w1 : cPred b ∉ S.toList := by
    intro hm
    have hin := (hmemS _).mp hm
    have hw1_pos : pos a (cPred b) = pos a b - 1 := by
      simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
    have h1 : pos a (cPred b) + 2 ≤ pos a b := hin.1.2.2
    rw [hw1_pos] at h1
    omega
  have hndIdx : (x :: (S.toList ++ [cPred b])).Nodup := by
    have htail : (S.toList ++ [cPred b]).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.nodup_toList S, by simp, ?_⟩
      intro u hu v hv huv
      rcases List.mem_singleton.mp hv with rfl
      rw [huv] at hu
      exact hnotS_w1 hu
    rw [List.nodup_cons]
    refine ⟨?_, htail⟩
    intro hm
    rcases List.mem_append.mp hm with hmS | hm1
    · exact hxnotS hmS
    · rcases List.mem_singleton.mp hm1 with hEq
      exact hw1x hEq.symm
  obtain ⟨W, hWp, hWsup⟩ :=
    exists_path_cyc_to_last hcyc S.toList hadj hndIdx
  have hlist : W.support = (x :: (S.toList ++ [cPred b])).map cyc := by
    rw [hWsup]
    simp
  have hCmem : ∀ z ∈ W.support, Cmem cyc z := by
    intro z hz
    rw [hlist] at hz
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
    exact ⟨k, rfl⟩
  have hnoH : ∀ z ∈ W.support, z ∉ H := by
    intro z hz hzH
    obtain ⟨k, hk⟩ := hCmem z hz
    exact hdisj z hzH k hk.symm
  refine ⟨W, hWp, hCmem, hnoH, ?_⟩
  intro t
  have hmemList : cyc t ∈ W.support ↔ t = x ∨ t ∈ S.toList ∨ t = cPred b := by
    rw [hWsup, List.mem_cons, hcyc.eq_iff, List.mem_map_of_injective hcyc,
      List.mem_append, List.mem_singleton]
  rw [hmemList]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hmemS t).mp h).1)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · by_cases htx : t = x
      · exact Or.inl htx
      · exact Or.inr (Or.inl ((hmemS t).mpr ⟨h, htx⟩))
    · exact Or.inr (Or.inr h)

/-- Path from `u_1` through all other strict interior vertices, then `w_1`, to `x`. -/
lemma exists_shell_u1_others_w1_to_x {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {x : Fin L} (hx : InInner a b x) (hd5 : 5 ≤ pos a b) :
    ∃ W : G.Walk (cyc (cSucc a)) (cyc x), W.IsPath ∧
      (∀ z ∈ W.support, Cmem cyc z) ∧
      (∀ z ∈ W.support, z ∉ H) ∧
      ∀ t : Fin L, cyc t ∈ W.support ↔
        t = cSucc a ∨ (InInner a b t ∧ t ≠ x) ∨ t = cPred b ∨ t = x := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hu1_pos : pos a (cSucc a) = 1 := by simpa [pos] using pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 := by
    simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hu1x : cSucc a ≠ x := by
    intro hEq
    have hp := congrArg (pos a) hEq
    have hx2 : 2 ≤ pos a x := hx.2.1
    rw [hu1_pos] at hp
    omega
  have hw1x : cPred b ≠ x := by
    intro hEq
    have hp := congrArg (pos a) hEq
    have hx3 : pos a x + 2 ≤ pos a b := hx.2.2
    rw [hw1_pos] at hp
    omega
  have hw1u1 : cPred b ≠ cSucc a := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hw1_pos, hu1_pos] at hp
    have hd4 : 4 ≤ pos a b := hx.1
    omega
  obtain ⟨y, hy, hyne⟩ := exists_other_inner_of_five_le hmax hconn hdisj hnext hx hd5
  let S : Finset (Fin L) := Finset.univ.filter (fun t => InInner a b t ∧ t ≠ x)
  have hmemS : ∀ t, t ∈ S.toList ↔ InInner a b t ∧ t ≠ x := by
    intro t
    simp [S]
  have hSne : S.Nonempty := by
    refine ⟨y, ?_⟩
    simp [S, hy, hyne]
  have hSlist_ne : S.toList ≠ [] := Finset.Nonempty.toList_ne_nil hSne
  obtain ⟨s, ts, hSts⟩ := List.exists_cons_of_ne_nil hSlist_ne
  have hs_in : InInner a b s := ((hmemS s).mp (by rw [hSts]; exact List.mem_cons_self)).1
  have hts_in : ∀ t ∈ ts, InInner a b t := by
    intro t ht
    have hm : t ∈ S.toList := by rw [hSts]; exact List.mem_cons_of_mem _ ht
    exact ((hmemS t).mp hm).1
  have hnd_ts : (s :: ts).Nodup := by
    rw [← hSts]
    exact Finset.nodup_toList S
  have hadj0 := adjList_u1_to_inner_to_w1_x hmax hconn hdisj hnext halpha B0
    s hs_in x hx ts hnd_ts hts_in
  let hpre : List (Fin L) := S.toList ++ [cPred b]
  have hadj' : AdjList G (cyc (cSucc a)) ((hpre ++ [x]).map cyc) := by
    dsimp [hpre]
    have hEq : (S.toList ++ [cPred b] ++ [x]) = S.toList ++ [cPred b, x] := by simp
    rw [hEq, hSts]
    exact hadj0
  have hnotS_u1 : cSucc a ∉ S.toList := by
    intro hm
    have hin := (hmemS _).mp hm
    have hfd : fdist a (cSucc a) = 1 := by simpa [pos] using hu1_pos
    have h2 : 2 ≤ fdist a (cSucc a) := hin.1.2.1
    rw [hfd] at h2
    omega
  have hnotS_w1 : cPred b ∉ S.toList := by
    intro hm
    have hin := (hmemS _).mp hm
    have h1 : pos a (cPred b) + 2 ≤ pos a b := hin.1.2.2
    rw [hw1_pos] at h1
    omega
  have hnotS_x : x ∉ S.toList := by
    intro hm
    exact ((hmemS x).mp hm).2 rfl
  have hnd_ux : [cPred b, x].Nodup := by
    simp [List.nodup_cons, hw1x]
  have hnd_append : (S.toList ++ [cPred b, x]).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList S, hnd_ux, ?_⟩
    intro u hu v hv huv
    rcases List.mem_cons.mp hv with hv1 | hvx
    · rw [huv, hv1] at hu
      exact hnotS_w1 hu
    · have hvx' : v = x := by simpa using hvx
      rw [huv, hvx'] at hu
      exact hnotS_x hu
  have hndIdx : (cSucc a :: (hpre ++ [x])).Nodup := by
    dsimp [hpre]
    have hEq : cSucc a :: (S.toList ++ [cPred b] ++ [x]) =
        cSucc a :: (S.toList ++ [cPred b, x]) := by simp
    rw [hEq, List.nodup_cons]
    refine ⟨?_, hnd_append⟩
    intro hm
    rcases List.mem_append.mp hm with hmS | hmux
    · exact hnotS_u1 hmS
    · rcases List.mem_cons.mp hmux with h1 | h2
      · exact hw1u1 h1.symm
      · have hx' : cSucc a = x := by simpa using h2
        exact hu1x hx'
  obtain ⟨W, hWp, hWsup⟩ :=
    exists_path_cyc_to_last hcyc hpre hadj' hndIdx
  have hlist : W.support =
      (cSucc a :: (S.toList ++ [cPred b, x])).map cyc := by
    rw [hWsup]
    dsimp [hpre]
    simp only [List.cons_append, List.map_cons, List.map_append]
    simp
  have hCmem : ∀ z ∈ W.support, Cmem cyc z := by
    intro z hz
    rw [hlist] at hz
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
    exact ⟨k, rfl⟩
  have hnoH : ∀ z ∈ W.support, z ∉ H := by
    intro z hz hzH
    obtain ⟨k, hk⟩ := hCmem z hz
    exact hdisj z hzH k hk.symm
  refine ⟨W, hWp, hCmem, hnoH, ?_⟩
  intro t
  have hmemList : cyc t ∈ W.support ↔
      t = cSucc a ∨ (t ∈ S.toList) ∨ t = cPred b ∨ t = x := by
    rw [hWsup, List.mem_cons, hcyc.eq_iff, List.mem_map_of_injective hcyc]
    dsimp [hpre]
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]
    tauto
  rw [hmemList]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hmemS t).mp h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hmemS t).mpr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

lemma chain7_pairTail {G : SimpleGraph V} {a b c d e f g h : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d) (w4 : G.Walk d e)
    (w5 : G.Walk e f) (w6 : G.Walk f g) (w7 : G.Walk g h)
    (h12 : w1.support.tail.Disjoint w2.support.tail)
    (h13 : w1.support.tail.Disjoint w3.support.tail)
    (h14 : w1.support.tail.Disjoint w4.support.tail)
    (h15 : w1.support.tail.Disjoint w5.support.tail)
    (h16 : w1.support.tail.Disjoint w6.support.tail)
    (h17 : w1.support.tail.Disjoint w7.support.tail)
    (h23 : w2.support.tail.Disjoint w3.support.tail)
    (h24 : w2.support.tail.Disjoint w4.support.tail)
    (h25 : w2.support.tail.Disjoint w5.support.tail)
    (h26 : w2.support.tail.Disjoint w6.support.tail)
    (h27 : w2.support.tail.Disjoint w7.support.tail)
    (h34 : w3.support.tail.Disjoint w4.support.tail)
    (h35 : w3.support.tail.Disjoint w5.support.tail)
    (h36 : w3.support.tail.Disjoint w6.support.tail)
    (h37 : w3.support.tail.Disjoint w7.support.tail)
    (h45 : w4.support.tail.Disjoint w5.support.tail)
    (h46 : w4.support.tail.Disjoint w6.support.tail)
    (h47 : w4.support.tail.Disjoint w7.support.tail)
    (h56 : w5.support.tail.Disjoint w6.support.tail)
    (h57 : w5.support.tail.Disjoint w7.support.tail)
    (h67 : w6.support.tail.Disjoint w7.support.tail) :
    (Chain.cons w1 (Chain.cons w2 (Chain.cons w3 (Chain.cons w4
      (Chain.cons w5 (Chain.cons w6 (Chain.cons w7 (Chain.nil (G := G) h)))))))).PairTail := by
  have h7 : ∀ t ∈ (Chain.nil (G := G) h).tails, w7.support.tail.Disjoint t := by
    intro t ht
    simp [Chain.tails] at ht
  have h6 : ∀ t ∈ (Chain.cons w7 (Chain.nil (G := G) h)).tails,
      w6.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h67
    · simp at ht
  have h5 : ∀ t ∈ (Chain.cons w6 (Chain.cons w7 (Chain.nil (G := G) h))).tails,
      w5.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h56
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h57
    · simp at ht
  have h4 : ∀ t ∈ (Chain.cons w5 (Chain.cons w6 (Chain.cons w7
      (Chain.nil (G := G) h)))).tails, w4.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h45
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h46
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h47
    · simp at ht
  have h3 : ∀ t ∈ (Chain.cons w4 (Chain.cons w5 (Chain.cons w6
      (Chain.cons w7 (Chain.nil (G := G) h))))).tails,
      w3.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h34
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h35
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h36
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h37
    · simp at ht
  have h2 : ∀ t ∈ (Chain.cons w3 (Chain.cons w4 (Chain.cons w5
      (Chain.cons w6 (Chain.cons w7 (Chain.nil (G := G) h)))))).tails,
      w2.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h23
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h24
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h25
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h26
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h27
    · simp at ht
  have h1 : ∀ t ∈ (Chain.cons w2 (Chain.cons w3 (Chain.cons w4 (Chain.cons w5
      (Chain.cons w6 (Chain.cons w7 (Chain.nil (G := G) h))))))).tails,
      w1.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h12
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h13
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h14
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h15
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h16
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h17
    · simp at ht
  exact ⟨⟨⟨⟨⟨⟨⟨trivial, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩

lemma mem_tails7_iff {G : SimpleGraph V} {a b c d e f g h : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d) (w4 : G.Walk d e)
    (w5 : G.Walk e f) (w6 : G.Walk f g) (w7 : G.Walk g h) {z : V} :
    z ∈ (Chain.cons w1 (Chain.cons w2 (Chain.cons w3 (Chain.cons w4
      (Chain.cons w5 (Chain.cons w6 (Chain.cons w7 (Chain.nil (G := G) h)))))))).tails.flatten ↔
      z ∈ w1.support.tail ∨ z ∈ w2.support.tail ∨
        z ∈ w3.support.tail ∨ z ∈ w4.support.tail ∨
        z ∈ w5.support.tail ∨ z ∈ w6.support.tail ∨ z ∈ w7.support.tail := by
  simp [Chain.tails]

lemma list_disjoint_symm {α : Type*} {l1 l2 : List α} (h : l1.Disjoint l2) :
    l2.Disjoint l1 := by
  rw [List.disjoint_left] at h ⊢
  intro x hx2 hx1
  exact h hx1 hx2

/-- Tails of two walks made only of cycle vertices are disjoint if no cycle index
can occur in both tails. -/
lemma cycle_walk_tails_disjoint_of {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {u1 v1 u2 v2 : V} {w1 : G.Walk u1 v1} {w2 : G.Walk u2 v2}
    (h1C : ∀ z ∈ w1.support.tail, Cmem cyc z)
    (h2C : ∀ z ∈ w2.support.tail, Cmem cyc z)
    (hsep : ∀ t : Fin L, cyc t ∈ w1.support.tail → cyc t ∈ w2.support.tail → False) :
    w1.support.tail.Disjoint w2.support.tail := by
  rw [List.disjoint_left]
  intro z hz1 hz2
  obtain ⟨t, rfl⟩ := h1C z hz1
  exact hsep t hz1 hz2

/-- Core of clause (7), case `x = w_1`: the spanning path has five pieces. -/
lemma lemma5_7_xw1_core {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn i y z : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hi : AttIdx G cyc H i) (hja : j ≠ a) (hji : pos a j < pos a i)
    (Bi : Arc G cyc H (cyc (cSucc i)) (cyc (cPred jn)))
    (B : Arc G cyc H (cyc (cPred b)) (cyc y))
    (F : G.Walk (cyc y) (cyc z))
    (hyz : (y = jn ∧ z = i) ∨ (y = i ∧ z = jn))
    (hFpath : F.IsPath)
    (hFC : ∀ u ∈ F.support.tail, Cmem cyc u)
    (hFnotH : ∀ u ∈ F.support, u ∉ H)
    (hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
      pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ y)
    (hzAtt : AttIdx G cyc H z) (hbz : b ≠ z) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd2 : 2 ≤ pos a b := by
    simpa [pos] using hnext.fdist_ge_two hmax hconn hdisj
  have hjb := att_pos_bounds_of_next hmax hconn hdisj hnext hnextj.att_a hja
  have hia : i ≠ a := by
    intro hEq
    subst i
    rw [pos_self a] at hji
    omega
  have hib := att_pos_bounds_of_next hmax hconn hdisj hnext hi hia
  obtain ⟨hjn_ne_a, hpj_lt_pjn, hpjn_le_pi⟩ :=
    next_att_pos_of_later hnext hnextj hi hji hja
  have hpj_ge : pos a b ≤ pos a j := hjb.1
  have hpi_le : pos a i ≤ L - 2 := hib.2
  have hjn_ne_b : jn ≠ b := IsNextAtt.att_b_ne_of_ne_att_a hnext hnextj hja
  have hu1_pos : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hwj_pos : pos a (cPred jn) = pos a jn - 1 := by
    simpa using pos_cPred_of_ne (base := a) (a := jn) hjn_ne_a.symm
  have hui_pos : pos a (cSucc i) = pos a i + 1 := by
    have hlt : pos a i + 1 < L := by
      have := pos_lt a i
      omega
    exact pos_cSucc_of_lt hL hlt
  have hpy_ge : pos a jn ≤ pos a y := by
    rcases hyz with ⟨hy1, _⟩ | ⟨hy1, _⟩
    · rw [hy1]
    · rw [hy1]
      exact hpjn_le_pi
  have hpy_le : pos a y ≤ pos a i := by
    rcases hyz with ⟨hy1, _⟩ | ⟨hy1, _⟩
    · rw [hy1]
      exact hpjn_le_pi
    · rw [hy1]
  have hwy : cPred b ≠ y := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hw1_pos] at hp
    omega
  have huiy : cSucc i ≠ y := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hui_pos] at hp
    omega
  let W1 : G.Walk (cyc b) (cyc (cPred jn)) := cycSegWalk hc b (cPred jn)
  let W2 : G.Walk (cyc (cPred jn)) (cyc (cSucc i)) := Bi.symm.p
  let W3 : G.Walk (cyc (cSucc i)) (cyc (cPred b)) := cycSegWalk hc (cSucc i) (cPred b)
  let W4 : G.Walk (cyc (cPred b)) (cyc y) := B.p
  let W5 : G.Walk (cyc y) (cyc z) := F
  have hW1p : W1.IsPath := cycSegWalk_isPath hc b (cPred jn)
  have hW2p : W2.IsPath := Bi.symm.isPath
  have hW3p : W3.IsPath := cycSegWalk_isPath hc (cSucc i) (cPred b)
  have hW4p : W4.IsPath := B.isPath
  have hW5p : W5.IsPath := hFpath
  have hbwj : pos a b ≤ pos a (cPred jn) := by omega
  have hw1ui : pos a (cPred b) < pos a (cSucc i) := by omega
  have hnu : cPred jn ≠ cSucc i := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hwj_pos, hui_pos] at hp
    omega
  have hW1inf : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
      pos a b < pos a t ∧ pos a t ≤ pos a (cPred jn) := by
    intro t
    exact mem_cycSegWalk_tail_pos_of_le hc (base := a) hbwj
  have hW3inf : ∀ t : Fin L, cyc t ∈ W3.support.tail ↔
      pos a (cSucc i) < pos a t ∨ pos a t ≤ pos a (cPred b) := by
    intro t
    exact mem_cycSegWalk_tail_pos_of_gt hc (base := a) hw1ui
  have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u :=
    fun u hu => cycSegWalk_tail_mem_Cmem hc b (cPred jn) hu
  have hW3C : ∀ u ∈ W3.support.tail, Cmem cyc u :=
    fun u hu => cycSegWalk_tail_mem_Cmem hc (cSucc i) (cPred b) hu
  have D12 : W1.support.tail.Disjoint W2.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C Bi.symm ⟨cSucc i, rfl⟩ hW1C ?_
    intro hm
    have hp := (hW1inf (cSucc i)).mp hm
    rw [hui_pos, hwj_pos] at hp
    omega
  have D13 : W1.support.tail.Disjoint W3.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hW3C ?_
    intro t h1 h3
    have p1 := (hW1inf t).mp h1
    have p3 := (hW3inf t).mp h3
    rw [hwj_pos] at p1
    rw [hui_pos, hw1_pos] at p3
    rcases p3 with hgt | hle <;> omega
  have D14 : W1.support.tail.Disjoint W4.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B ⟨y, rfl⟩ hW1C ?_
    intro hm
    have hp := (hW1inf y).mp hm
    rw [hwj_pos] at hp
    omega
  have D15 : W1.support.tail.Disjoint W5.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hFC ?_
    intro t h1 h5
    have p1 := (hW1inf t).mp h1
    have p5 := (hFtail t).mp h5
    rw [hwj_pos] at p1
    omega
  have D23 : W2.support.tail.Disjoint W3.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi.symm ⟨cSucc i, rfl⟩ hW3C ?_
    exact start_not_mem_tail hW3p
  have D24 : W2.support.tail.Disjoint W4.support.tail := by
    refine arc_tail_disjoint_of_no_share_interior Bi.symm B
      ⟨cSucc i, rfl⟩ ⟨y, rfl⟩ ?_ ?_
    · intro hEq
      exact huiy (hcyc hEq)
    · intro u hz2 hz2x hz2y hz4 hz4x hz4y
      have hzBi : u ∈ Bi.p.support := by simpa [Arc.symm] using hz2
      have hzBs : u ∈ B.symm.p.support := by simpa [Arc.symm] using hz4
      exact shared_interior_false_of_WPred_ends hmax hconn hdisj hjn_ne_b
        hnextj.att_b hnext.att_b Bi B.symm
        hzBi hz2y hz2x hzBs hz4y hz4x
  have D25 : W2.support.tail.Disjoint W5.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi.symm ⟨cSucc i, rfl⟩ hFC ?_
    intro hm
    have p5 := (hFtail (cSucc i)).mp hm
    rw [hui_pos] at p5
    omega
  have D34 : W3.support.tail.Disjoint W4.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B ⟨y, rfl⟩ hW3C ?_
    intro hm
    have p3 := (hW3inf y).mp hm
    rw [hui_pos, hw1_pos] at p3
    rcases p3 with hgt | hle <;> omega
  have D35 : W3.support.tail.Disjoint W5.support.tail := by
    refine cycle_walk_tails_disjoint_of hW3C hFC ?_
    intro t h3 h5
    have p3 := (hW3inf t).mp h3
    have p5 := (hFtail t).mp h5
    rw [hui_pos, hw1_pos] at p3
    rcases p3 with hgt | hle <;> omega
  have D45 : W4.support.tail.Disjoint W5.support.tail := by
    refine arc_tail_disjoint_of_tail_C B ⟨y, rfl⟩ hFC ?_
    exact start_not_mem_tail hFpath
  let C : Chain V G (cyc b) (cyc z) :=
    Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
      (Chain.cons W5 (Chain.nil (G := G) (cyc z))))))
  have hAll : C.AllPath := ⟨hW1p, hW2p, hW3p, hW4p, hW5p, trivial⟩
  have hPair : C.PairTail :=
    chain5_pairTail W1 W2 W3 W4 W5 D12 D13 D14 D15 D23 D24 D25 D34 D35 D45
  have hsnot : cyc b ∉ C.tails.flatten := by
    intro hm
    rw [mem_tails5_iff] at hm
    rcases hm with h1 | hrest
    · have hp := (hW1inf b).mp h1
      omega
    rcases hrest with h2 | hrest
    · have hEq := arc_Cmem_of_mem_tail Bi.symm ⟨cSucc i, rfl⟩ h2 ⟨b, rfl⟩
      have hEq' := hcyc hEq
      have hp := congrArg (pos a) hEq'
      rw [hui_pos] at hp
      omega
    rcases hrest with h3 | hrest
    · have p3 := (hW3inf b).mp h3
      rw [hui_pos, hw1_pos] at p3
      rcases p3 with hgt | hle <;> omega
    rcases hrest with h4 | h5
    · have hEq := arc_Cmem_of_mem_tail B ⟨y, rfl⟩ h4 ⟨b, rfl⟩
      have hEq' := hcyc hEq
      have hp := congrArg (pos a) hEq'
      omega
    · have p5 := (hFtail b).mp h5
      omega
  have hmem2 : cyc (cSucc i) ∈ W2.support.tail :=
    arc_end_mem_tail Bi.symm (fun h => hnu (hcyc h))
  have hcover : ∀ t : Fin L, cyc t = cyc b ∨ cyc t ∈ C.tails.flatten := by
    intro t
    by_cases htb : t = b
    · left
      rw [htb]
    · right
      rw [mem_tails5_iff]
      by_cases hlow : pos a t ≤ pos a (cPred b)
      · refine Or.inr (Or.inr (Or.inl ?_))
        rw [hW3inf t]
        exact Or.inr hlow
      · have hpt_gt_w1 : pos a (cPred b) < pos a t := lt_of_not_ge hlow
        have hpt_ne_b : pos a t ≠ pos a b := fun h => htb (pos_injective a h)
        have hpt_gt_b : pos a b < pos a t := by
          rw [hw1_pos] at hpt_gt_w1
          omega
        by_cases hW1le : pos a t ≤ pos a (cPred jn)
        · left
          rw [hW1inf t]
          exact ⟨hpt_gt_b, hW1le⟩
        · have hlt_wj : pos a (cPred jn) < pos a t := lt_of_not_ge hW1le
          have hge_q : pos a jn ≤ pos a t := by
            rw [hwj_pos] at hlt_wj
            omega
          by_cases hle_r : pos a t ≤ pos a i
          · by_cases hty : t = y
            · have hmemB : cyc y ∈ W4.support.tail :=
                arc_end_mem_tail B (fun h => hwy (hcyc h))
              rw [hty]
              exact Or.inr (Or.inr (Or.inr (Or.inl hmemB)))
            · have hmemF : cyc t ∈ W5.support.tail :=
                (hFtail t).mpr ⟨hge_q, hle_r, hty⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr hmemF)))
          · by_cases hpi_eq : pos a t = pos a (cSucc i)
            · have htui : t = cSucc i := pos_injective a (by
                rw [hpi_eq, hui_pos])
              rw [htui]
              exact Or.inr (Or.inl hmem2)
            · have hgt : pos a (cSucc i) < pos a t := by
                rw [hui_pos]
                omega
              refine Or.inr (Or.inr (Or.inl ?_))
              rw [hW3inf t]
              exact Or.inl hgt
  have hnoH : ∀ u, u = cyc b ∨ u ∈ C.tails.flatten → u ∉ H := by
    intro u hu huH
    rcases hu with hu | hu
    · rw [hu] at huH
      exact hdisj (cyc b) huH b rfl
    · rw [mem_tails5_iff] at hu
      rcases hu with h1 | hrest
      · exact cycSegWalk_support_not_mem_H hc hdisj b (cPred jn) u
          (List.mem_of_mem_tail h1) huH
      rcases hrest with h2 | hrest
      · exact arc_support_not_mem_H_of_cycle_endpoints Bi.symm
          ⟨cPred jn, rfl⟩ ⟨cSucc i, rfl⟩ hdisj u (List.mem_of_mem_tail h2) huH
      rcases hrest with h3 | hrest
      · exact cycSegWalk_support_not_mem_H hc hdisj (cSucc i) (cPred b) u
          (List.mem_of_mem_tail h3) huH
      rcases hrest with h4 | h5
      · exact arc_support_not_mem_H_of_cycle_endpoints B
          ⟨cPred b, rfl⟩ ⟨y, rfl⟩ hdisj u (List.mem_of_mem_tail h4) huH
      · exact hFnotH u (List.mem_of_mem_tail h5) huH
  exact false_of_spanning_chain hmax hconn hdisj hnext.att_b hzAtt hbz C
    hAll hPair hsnot hcover hnoH

/-- Clause (7), case `x = w_1`. -/
lemma lemma5_7_xw1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn i y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hi : AttIdx G cyc H i) (hja : j ≠ a) (hji : pos a j < pos a i)
    (Bi : Arc G cyc H (cyc (cSucc i)) (cyc (cPred jn)))
    (B : Arc G cyc H (cyc (cPred b)) (cyc y))
    (hy : y = jn ∨ y = i) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hb_le_j : pos a b ≤ pos a j := by
    have := hnext.min hnextj.att_a hja
    simpa [pos] using this
  have hbi : b ≠ i := by
    intro hEq
    have hp : pos a i = pos a b := by rw [hEq]
    omega
  have hjn_ne_b : jn ≠ b := IsNextAtt.att_b_ne_of_ne_att_a hnext hnextj hja
  obtain ⟨_, _, hpjn_le_pi⟩ :=
    next_att_pos_of_later hnext hnextj hi hji hja
  rcases hy with hy | hy
  · subst y
    let F : G.Walk (cyc jn) (cyc i) := cycSegWalk hc jn i
    have hFpath : F.IsPath := cycSegWalk_isPath hc jn i
    have hFC : ∀ u ∈ F.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_tail_mem_Cmem hc jn i hu
    have hFnotH : ∀ u ∈ F.support, u ∉ H := by
      intro u hu
      exact cycSegWalk_support_not_mem_H hc hdisj jn i u hu
    have hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
        pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ jn := by
      intro t
      rw [show cyc t ∈ F.support.tail ↔
          pos a jn < pos a t ∧ pos a t ≤ pos a i from
        mem_cycSegWalk_tail_pos_of_le hc (base := a) hpjn_le_pi]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨le_of_lt h1, h2, fun ht => by
          rw [ht] at h1
          exact lt_irrefl _ h1⟩
      · rintro ⟨h1, h2, hne⟩
        refine ⟨?_, h2⟩
        exact lt_of_le_of_ne h1 (fun he => hne (pos_injective a he).symm)
    exact lemma5_7_xw1_core hmax hconn hdisj hnext hnextj hi hja hji Bi B F
      (Or.inl ⟨rfl, rfl⟩) hFpath hFC hFnotH hFtail hi hbi
  · subst y
    let F : G.Walk (cyc i) (cyc jn) := (cycSegWalk hc jn i).reverse
    have hFpath : F.IsPath := (cycSegWalk_isPath hc jn i).reverse
    have hFC : ∀ u ∈ F.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_reverse_tail_mem_Cmem hc jn i hu
    have hFnotH : ∀ u ∈ F.support, u ∉ H := by
      intro u hu
      apply cycSegWalk_support_not_mem_H hc hdisj jn i u
      simpa [F] using hu
    have hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
        pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ i := by
      intro t
      rw [show cyc t ∈ F.support.tail ↔
          pos a jn ≤ pos a t ∧ pos a t < pos a i from
        mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hpjn_le_pi]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, le_of_lt h2, fun ht => by
          rw [ht] at h2
          exact lt_irrefl _ h2⟩
      · rintro ⟨h1, h2, hne⟩
        refine ⟨h1, ?_⟩
        exact lt_of_le_of_ne h2 (fun he => hne (pos_injective a he))
    exact lemma5_7_xw1_core hmax hconn hdisj hnext hnextj hi hja hji Bi B F
      (Or.inr ⟨rfl, rfl⟩) hFpath hFC hFnotH hFtail hnextj.att_b
      (fun h => hjn_ne_b h.symm)

/-- Core of clause (7), case `x = u_1`: a seven-piece spanning path. -/
lemma lemma5_7_xu1_core {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn i y z : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hi : AttIdx G cyc H i) (hja : j ≠ a) (hji : pos a j < pos a i)
    (Bi : Arc G cyc H (cyc (cSucc i)) (cyc (cPred jn)))
    (S : G.Walk (cyc (cPred b)) (cyc (cSucc a)))
    (hSp : S.IsPath)
    (hSC : ∀ u ∈ S.support.tail, Cmem cyc u)
    (hSnotH : ∀ u ∈ S.support, u ∉ H)
    (hStail : ∀ t : Fin L, cyc t ∈ S.support.tail ↔
      1 ≤ pos a t ∧ pos a t ≤ pos a b - 2)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (F : G.Walk (cyc y) (cyc z))
    (hyz : (y = jn ∧ z = i) ∨ (y = i ∧ z = jn))
    (hFpath : F.IsPath)
    (hFC : ∀ u ∈ F.support.tail, Cmem cyc u)
    (hFnotH : ∀ u ∈ F.support, u ∉ H)
    (hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
      pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ y)
    (hzAtt : AttIdx G cyc H z) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd2 : 2 ≤ pos a b := by
    simpa [pos] using hnext.fdist_ge_two hmax hconn hdisj
  have hjb := att_pos_bounds_of_next hmax hconn hdisj hnext hnextj.att_a hja
  have hia : i ≠ a := by
    intro hEq
    subst i
    rw [pos_self a] at hji
    omega
  have hib := att_pos_bounds_of_next hmax hconn hdisj hnext hi hia
  obtain ⟨hjn_ne_a, hpj_lt_pjn, hpjn_le_pi⟩ :=
    next_att_pos_of_later hnext hnextj hi hji hja
  have hpj_ge : pos a b ≤ pos a j := hjb.1
  have hpi_le : pos a i ≤ L - 2 := hib.2
  have hjn_ne_b : jn ≠ b := IsNextAtt.att_b_ne_of_ne_att_a hnext hnextj hja
  have hu1_pos : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hwj_pos : pos a (cPred jn) = pos a jn - 1 := by
    simpa using pos_cPred_of_ne (base := a) (a := jn) hjn_ne_a.symm
  have hui_pos : pos a (cSucc i) = pos a i + 1 := by
    have hlt : pos a i + 1 < L := by
      have := pos_lt a i
      omega
    exact pos_cSucc_of_lt hL hlt
  have hpy_ge : pos a jn ≤ pos a y := by
    rcases hyz with ⟨hy1, _⟩ | ⟨hy1, _⟩
    · rw [hy1]
    · rw [hy1]
      exact hpjn_le_pi
  have hpy_le : pos a y ≤ pos a i := by
    rcases hyz with ⟨hy1, _⟩ | ⟨hy1, _⟩
    · rw [hy1]
      exact hpjn_le_pi
    · rw [hy1]
  have haz : a ≠ z := by
    rcases hyz with ⟨_, hz⟩ | ⟨_, hz⟩
    · rw [hz]
      exact hia.symm
    · rw [hz]
      exact hjn_ne_a.symm
  have huiy : cSucc a ≠ y := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hu1_pos] at hp
    omega
  have hwy : cPred b ≠ y := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hw1_pos] at hp
    omega
  have hnu : cPred jn ≠ cSucc i := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hwj_pos, hui_pos] at hp
    omega
  have hwjui : cyc (cPred jn) ≠ cyc (cSucc i) := fun h => hnu (hcyc h)
  let W1 : G.Walk (cyc a) (cyc (cSucc i)) :=
    (cycSegWalk hc (cSucc i) a).reverse
  let W2 : G.Walk (cyc (cSucc i)) (cyc (cPred jn)) := Bi.p
  let W3 : G.Walk (cyc (cPred jn)) (cyc b) :=
    (cycSegWalk hc b (cPred jn)).reverse
  let W4 : G.Walk (cyc b) (cyc (cPred b)) :=
    (cycSegWalk hc (cPred b) b).reverse
  let W5 : G.Walk (cyc (cPred b)) (cyc (cSucc a)) := S
  let W6 : G.Walk (cyc (cSucc a)) (cyc y) := B.p
  let W7 : G.Walk (cyc y) (cyc z) := F
  have hW1p : W1.IsPath := (cycSegWalk_isPath hc (cSucc i) a).reverse
  have hW2p : W2.IsPath := Bi.isPath
  have hW3p : W3.IsPath := (cycSegWalk_isPath hc b (cPred jn)).reverse
  have hW4p : W4.IsPath := (cycSegWalk_isPath hc (cPred b) b).reverse
  have hW5p : W5.IsPath := hSp
  have hW6p : W6.IsPath := B.isPath
  have hW7p : W7.IsPath := hFpath
  have hgt1 : pos a a < pos a (cSucc i) := by
    rw [pos_self, hui_pos]
    omega
  have hbwj : pos a b ≤ pos a (cPred jn) := by omega
  have hw1b : pos a (cPred b) ≤ pos a b := by omega
  have hW1inf : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
      pos a (cSucc i) ≤ pos a t := by
    intro t
    rw [show cyc t ∈ W1.support.tail ↔
        pos a (cSucc i) ≤ pos a t ∨ pos a t < pos a a from
      mem_cycSegWalk_reverse_tail_pos_of_gt hc (base := a) hgt1]
    rw [pos_self a]
    omega
  have hW3inf : ∀ t : Fin L, cyc t ∈ W3.support.tail ↔
      pos a b ≤ pos a t ∧ pos a t < pos a (cPred jn) := by
    intro t
    exact mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hbwj
  have hW4inf : ∀ t : Fin L, cyc t ∈ W4.support.tail ↔
      pos a (cPred b) ≤ pos a t ∧ pos a t < pos a b := by
    intro t
    exact mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hw1b
  have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u :=
    fun u hu => cycSegWalk_reverse_tail_mem_Cmem hc (cSucc i) a hu
  have hW3C : ∀ u ∈ W3.support.tail, Cmem cyc u :=
    fun u hu => cycSegWalk_reverse_tail_mem_Cmem hc b (cPred jn) hu
  have hW4C : ∀ u ∈ W4.support.tail, Cmem cyc u :=
    fun u hu => cycSegWalk_reverse_tail_mem_Cmem hc (cPred b) b hu
  have hW2endC : Cmem cyc (cyc (cPred jn)) := ⟨cPred jn, rfl⟩
  have hW6endC : Cmem cyc (cyc y) := ⟨y, rfl⟩
  have hW2end_not_W1 : cyc (cPred jn) ∉ W1.support.tail := by
    intro hm
    have hp := (hW1inf (cPred jn)).mp hm
    omega
  have D12 : W1.support.tail.Disjoint W2.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C Bi hW2endC hW1C hW2end_not_W1
  have D13 : W1.support.tail.Disjoint W3.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hW3C ?_
    intro t h1 h3
    have p1 := (hW1inf t).mp h1
    have p3 := (hW3inf t).mp h3
    rw [hui_pos] at p1
    rw [hwj_pos] at p3
    omega
  have D14 : W1.support.tail.Disjoint W4.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hW4C ?_
    intro t h1 h4
    have p1 := (hW1inf t).mp h1
    have p4 := (hW4inf t).mp h4
    rw [hui_pos] at p1
    rw [hw1_pos] at p4
    omega
  have D15 : W1.support.tail.Disjoint W5.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hSC ?_
    intro t h1 h5
    have p1 := (hW1inf t).mp h1
    have p5 := (hStail t).mp h5
    rw [hui_pos] at p1
    omega
  have D16 : W1.support.tail.Disjoint W6.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B hW6endC hW1C ?_
    intro hm
    have hp := (hW1inf y).mp hm
    rw [hui_pos] at hp
    omega
  have D17 : W1.support.tail.Disjoint W7.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hFC ?_
    intro t h1 h7
    have p1 := (hW1inf t).mp h1
    have p7 := (hFtail t).mp h7
    rw [hui_pos] at p1
    omega
  have hwj_not_W3 : cyc (cPred jn) ∉ W3.support.tail := by
    intro hm
    have hp := (hW3inf (cPred jn)).mp hm
    omega
  have D23 : W2.support.tail.Disjoint W3.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi hW2endC hW3C hwj_not_W3
  have hwj_not_W4 : cyc (cPred jn) ∉ W4.support.tail := by
    intro hm
    have hp := (hW4inf (cPred jn)).mp hm
    rw [hwj_pos] at hp
    omega
  have D24 : W2.support.tail.Disjoint W4.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi hW2endC hW4C hwj_not_W4
  have hwj_not_W5 : cyc (cPred jn) ∉ W5.support.tail := by
    intro hm
    have hp := (hStail (cPred jn)).mp hm
    rw [hwj_pos] at hp
    omega
  have D25 : W2.support.tail.Disjoint W5.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi hW2endC hSC hwj_not_W5
  have hwj_ne_y : cyc (cPred jn) ≠ cyc y := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hwj_pos] at hp
    omega
  have D26 : W2.support.tail.Disjoint W6.support.tail := by
    refine arc_tail_disjoint_of_USucc_starts hmax hconn hdisj hia hi hnext.att_a
      hW2endC hW6endC hwj_ne_y Bi B
  have hwj_not_W7 : cyc (cPred jn) ∉ W7.support.tail := by
    intro hm
    have hp := (hFtail (cPred jn)).mp hm
    rw [hwj_pos] at hp
    omega
  have D27 : W2.support.tail.Disjoint W7.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi hW2endC hFC hwj_not_W7
  have D34 : W3.support.tail.Disjoint W4.support.tail := by
    refine cycle_walk_tails_disjoint_of hW3C hW4C ?_
    intro t h3 h4
    have p3 := (hW3inf t).mp h3
    have p4 := (hW4inf t).mp h4
    rw [hw1_pos] at p4
    omega
  have D35 : W3.support.tail.Disjoint W5.support.tail := by
    refine cycle_walk_tails_disjoint_of hW3C hSC ?_
    intro t h3 h5
    have p3 := (hW3inf t).mp h3
    have p5 := (hStail t).mp h5
    omega
  have D36 : W3.support.tail.Disjoint W6.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B hW6endC hW3C ?_
    intro hm
    have hp := (hW3inf y).mp hm
    rw [hwj_pos] at hp
    omega
  have D37 : W3.support.tail.Disjoint W7.support.tail := by
    refine cycle_walk_tails_disjoint_of hW3C hFC ?_
    intro t h3 h7
    have p3 := (hW3inf t).mp h3
    have p7 := (hFtail t).mp h7
    rw [hwj_pos] at p3
    omega
  have D45 : W4.support.tail.Disjoint W5.support.tail := by
    refine cycle_walk_tails_disjoint_of hW4C hSC ?_
    intro t h4 h5
    have p4 := (hW4inf t).mp h4
    have p5 := (hStail t).mp h5
    rw [hw1_pos] at p4
    omega
  have D46 : W4.support.tail.Disjoint W6.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B hW6endC hW4C ?_
    intro hm
    have hp := (hW4inf y).mp hm
    rw [hw1_pos] at hp
    omega
  have D47 : W4.support.tail.Disjoint W7.support.tail := by
    refine cycle_walk_tails_disjoint_of hW4C hFC ?_
    intro t h4 h7
    have p4 := (hW4inf t).mp h4
    have p7 := (hFtail t).mp h7
    rw [hw1_pos] at p4
    omega
  have D56 : W5.support.tail.Disjoint W6.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B hW6endC hSC ?_
    intro hm
    have hp := (hStail y).mp hm
    omega
  have D57 : W5.support.tail.Disjoint W7.support.tail := by
    refine cycle_walk_tails_disjoint_of hSC hFC ?_
    intro t h5 h7
    have p5 := (hStail t).mp h5
    have p7 := (hFtail t).mp h7
    omega
  have D67 : W6.support.tail.Disjoint W7.support.tail := by
    refine arc_tail_disjoint_of_tail_C B hW6endC hFC ?_
    exact start_not_mem_tail hFpath
  let C : Chain V G (cyc a) (cyc z) :=
    Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
      (Chain.cons W5 (Chain.cons W6 (Chain.cons W7
        (Chain.nil (G := G) (cyc z))))))))
  have hAll : C.AllPath :=
    ⟨hW1p, hW2p, hW3p, hW4p, hW5p, hW6p, hW7p, trivial⟩
  have hPair : C.PairTail :=
    chain7_pairTail W1 W2 W3 W4 W5 W6 W7
      D12 D13 D14 D15 D16 D17 D23 D24 D25 D26 D27
      D34 D35 D36 D37 D45 D46 D47 D56 D57 D67
  have hmem2 : cyc (cPred jn) ∈ W2.support.tail :=
    arc_end_mem_tail Bi (fun h => hnu (hcyc h).symm)
  have hsnot : cyc a ∉ C.tails.flatten := by
    intro hm
    rw [mem_tails7_iff] at hm
    rcases hm with h1 | hrest
    · have hp := (hW1inf a).mp h1
      rw [hui_pos, pos_self] at hp
      omega
    rcases hrest with h2 | hrest
    · have hEq := arc_Cmem_of_mem_tail Bi hW2endC h2 ⟨a, rfl⟩
      have hp := congrArg (pos a) (hcyc hEq)
      rw [hwj_pos, pos_self] at hp
      omega
    rcases hrest with h3 | hrest
    · have hp := (hW3inf a).mp h3
      rw [pos_self] at hp
      omega
    rcases hrest with h4 | hrest
    · have hp := (hW4inf a).mp h4
      rw [pos_self] at hp
      omega
    rcases hrest with h5 | hrest
    · have hp := (hStail a).mp h5
      rw [pos_self] at hp
      omega
    rcases hrest with h6 | h7
    · have hEq := arc_Cmem_of_mem_tail B hW6endC h6 ⟨a, rfl⟩
      have hp := congrArg (pos a) (hcyc hEq)
      rw [pos_self] at hp
      omega
    · have hp := (hFtail a).mp h7
      rw [pos_self] at hp
      omega
  have hcover : ∀ t : Fin L, cyc t = cyc a ∨ cyc t ∈ C.tails.flatten := by
    intro t
    by_cases hta : t = a
    · left
      rw [hta]
    · right
      rw [mem_tails7_iff]
      have hpt_pos : 1 ≤ pos a t := by
        by_contra hnot
        have h0 : pos a t = 0 := by omega
        apply hta
        apply pos_injective a
        rw [h0, pos_self]
      by_cases hlow : pos a t ≤ pos a b - 2
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        exact (hStail t).mpr ⟨hpt_pos, hlow⟩
      · have hge_dm1 : pos a b - 1 ≤ pos a t := by omega
        by_cases hw1p : pos a t = pos a b - 1
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          rw [hW4inf t]
          rw [hw1_pos]
          exact ⟨by omega, by omega⟩
        · have hge_d : pos a b ≤ pos a t := by omega
          by_cases hW3le : pos a t < pos a (cPred jn)
          · refine Or.inr (Or.inr (Or.inl ?_))
            rw [hW3inf t]
            exact ⟨hge_d, hW3le⟩
          · have hge_wj : pos a (cPred jn) ≤ pos a t := le_of_not_gt hW3le
            by_cases htwj : t = cPred jn
            · rw [htwj]
              exact Or.inr (Or.inl hmem2)
            · have hpt_ne_wj : pos a t ≠ pos a (cPred jn) := by
                intro hp
                exact htwj (pos_injective a hp)
              have hge_q : pos a jn ≤ pos a t := by
                rw [hwj_pos] at hge_wj
                omega
              by_cases hle_r : pos a t ≤ pos a i
              · by_cases hty : t = y
                · have hmemB : cyc y ∈ W6.support.tail :=
                    arc_end_mem_tail B (fun h => huiy (hcyc h))
                  rw [hty]
                  exact Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inl hmemB)))))
                · have hmemF : cyc t ∈ W7.support.tail :=
                    (hFtail t).mpr ⟨hge_q, hle_r, hty⟩
                  exact Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inr hmemF)))))
              · have hgt_r : pos a i < pos a t := lt_of_not_ge hle_r
                have hge_ui : pos a (cSucc i) ≤ pos a t := by
                  rw [hui_pos]
                  omega
                refine Or.inl ?_
                exact (hW1inf t).mpr hge_ui
  have hnoH : ∀ u, u = cyc a ∨ u ∈ C.tails.flatten → u ∉ H := by
    intro u hu huH
    rcases hu with hu | hu
    · rw [hu] at huH
      exact hdisj (cyc a) huH a rfl
    · rw [mem_tails7_iff] at hu
      rcases hu with h1 | hrest
      · apply cycSegWalk_support_not_mem_H hc hdisj (cSucc i) a u
        · simpa [W1] using List.mem_of_mem_tail h1
        · exact huH
      rcases hrest with h2 | hrest
      · exact arc_support_not_mem_H_of_cycle_endpoints Bi
          ⟨cSucc i, rfl⟩ ⟨cPred jn, rfl⟩ hdisj u
          (List.mem_of_mem_tail h2) huH
      rcases hrest with h3 | hrest
      · apply cycSegWalk_support_not_mem_H hc hdisj b (cPred jn) u
        · simpa [W3] using List.mem_of_mem_tail h3
        · exact huH
      rcases hrest with h4 | hrest
      · apply cycSegWalk_support_not_mem_H hc hdisj (cPred b) b u
        · simpa [W4] using List.mem_of_mem_tail h4
        · exact huH
      rcases hrest with h5 | hrest
      · exact hSnotH u (List.mem_of_mem_tail h5) huH
      rcases hrest with h6 | h7
      · exact arc_support_not_mem_H_of_cycle_endpoints B
          ⟨cSucc a, rfl⟩ ⟨y, rfl⟩ hdisj u
          (List.mem_of_mem_tail h6) huH
      · exact hFnotH u (List.mem_of_mem_tail h7) huH
  exact false_of_spanning_chain hmax hconn hdisj hnext.att_a hzAtt haz C
    hAll hPair hsnot hcover hnoH

/-- Clause (7), case `x = u_1`. -/
lemma lemma5_7_xu1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn i y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hi : AttIdx G cyc H i) (hja : j ≠ a) (hji : pos a j < pos a i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (Bi : Arc G cyc H (cyc (cSucc i)) (cyc (cPred jn)))
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y))
    (hy : y = jn ∨ y = i) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd2 : 2 ≤ pos a b := by
    simpa [pos] using hnext.fdist_ge_two hmax hconn hdisj
  have hjb := att_pos_bounds_of_next hmax hconn hdisj hnext hnextj.att_a hja
  have hia : i ≠ a := by
    intro hEq
    subst i
    rw [pos_self a] at hji
    omega
  have hib := att_pos_bounds_of_next hmax hconn hdisj hnext hi hia
  obtain ⟨hjn_ne_a, hpj_lt_pjn, hpjn_le_pi⟩ :=
    next_att_pos_of_later hnext hnextj hi hji hja
  have hpi_le : pos a i ≤ L - 2 := hib.2
  have hu1_pos : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 := by
    simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  by_cases hb2 : pos a b = 2
  · have hw1u1 : cPred b = cSucc a := by
      apply pos_injective a
      rw [hw1_pos, hu1_pos]
      omega
    have B' : Arc G cyc H (cyc (cPred b)) (cyc y) := by
      simpa [hw1u1] using B
    exact lemma5_7_xw1 hmax hconn hdisj hnext hnextj hi hja hji Bi B' hy
  -- Build the shell and the final segment by cases on `y`.
  rcases hy with hy | hy
  · subst y
    let F : G.Walk (cyc jn) (cyc i) := cycSegWalk hc jn i
    have hFpath : F.IsPath := cycSegWalk_isPath hc jn i
    have hFC : ∀ u ∈ F.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_tail_mem_Cmem hc jn i hu
    have hFnotH : ∀ u ∈ F.support, u ∉ H := by
      intro u hu
      exact cycSegWalk_support_not_mem_H hc hdisj jn i u hu
    have hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
        pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ jn := by
      intro t
      rw [show cyc t ∈ F.support.tail ↔
          pos a jn < pos a t ∧ pos a t ≤ pos a i from
        mem_cycSegWalk_tail_pos_of_le hc (base := a) hpjn_le_pi]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨le_of_lt h1, h2, fun ht => by
          rw [ht] at h1
          exact lt_irrefl _ h1⟩
      · rintro ⟨h1, h2, hne⟩
        refine ⟨?_, h2⟩
        exact lt_of_le_of_ne h1 (fun he => hne (pos_injective a he).symm)
    have hzAtt : AttIdx G cyc H i := hi
    by_cases hb3 : pos a b = 3
    · let S : G.Walk (cyc (cPred b)) (cyc (cSucc a)) :=
        (cycSegWalk hc (cSucc a) (cPred b)).reverse
      have hSp : S.IsPath := (cycSegWalk_isPath hc (cSucc a) (cPred b)).reverse
      have hSC : ∀ u ∈ S.support.tail, Cmem cyc u := by
        intro u hu
        exact cycSegWalk_reverse_tail_mem_Cmem hc (cSucc a) (cPred b) hu
      have hSnotH : ∀ u ∈ S.support, u ∉ H := by
        intro u hu
        apply cycSegWalk_support_not_mem_H hc hdisj (cSucc a) (cPred b) u
        simpa [S] using hu
      have hStail : ∀ t : Fin L, cyc t ∈ S.support.tail ↔
          1 ≤ pos a t ∧ pos a t ≤ pos a b - 2 := by
        intro t
        have huv : pos a (cSucc a) ≤ pos a (cPred b) := by omega
        rw [show cyc t ∈ S.support.tail ↔
            pos a (cSucc a) ≤ pos a t ∧ pos a t < pos a (cPred b) from
          mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) huv]
        rw [hu1_pos, hw1_pos]
        omega
      exact lemma5_7_xu1_core hmax hconn hdisj hnext hnextj hi hja hji Bi S
        hSp hSC hSnotH hStail B F
        (Or.inl ⟨rfl, rfl⟩) hFpath hFC hFnotH hFtail hzAtt
    · have hd4 : 4 ≤ pos a b := by omega
      obtain ⟨S, hSp, hSC, hSnotH, hSsup⟩ :=
        exists_shell_w1_all_inner_u1 hmax hconn hdisj hnext halpha B0 hd4
      have hStail : ∀ t : Fin L, cyc t ∈ S.support.tail ↔
          1 ≤ pos a t ∧ pos a t ≤ pos a b - 2 := by
        intro t
        have hstart : cyc (cPred b) ∉ S.support.tail := start_not_mem_tail hSp
        rw [mem_tail_iff_of_isPath hSp]
        constructor
        · rintro ⟨hmem, hne⟩
          have hs := (hSsup t).mp hmem
          rcases hs with h | h | h
          · exact absurd (by rw [h]) hne
          · have hloF : 1 ≤ fdist a t := le_trans (by decide : 1 ≤ 2) h.2.1
            have hhiF : fdist a t ≤ fdist a b - 2 := by
              have := h.2.2
              omega
            exact ⟨by simpa [pos] using hloF, by simpa [pos] using hhiF⟩
          · rw [h]
            exact ⟨by omega, by omega⟩
        · rintro ⟨hlo, hhi⟩
          have hloF : 1 ≤ fdist a t := by simpa [pos] using hlo
          have hhiF : fdist a t ≤ fdist a b - 2 := by simpa [pos] using hhi
          have hd4F : 4 ≤ fdist a b := by simpa [pos] using hd4
          have hne : cyc t ≠ cyc (cPred b) := by
            intro hEq
            have ht : t = cPred b := hcyc hEq
            have hp := congrArg (pos a) ht
            rw [hw1_pos] at hp
            omega
          refine ⟨(hSsup t).mpr ?_, hne⟩
          by_cases h1 : pos a t = 1
          · right; right
            apply pos_injective a
            rw [h1, hu1_pos]
          · right; left
            have h1F : fdist a t ≠ 1 := by
              intro hEq
              exact h1 (by simpa [pos] using hEq)
            exact ⟨hd4F, by omega, by omega⟩
      exact lemma5_7_xu1_core hmax hconn hdisj hnext hnextj hi hja hji Bi S
        hSp (fun u hu => hSC u (List.mem_of_mem_tail hu)) hSnotH hStail B F
        (Or.inl ⟨rfl, rfl⟩) hFpath hFC hFnotH hFtail hzAtt
  · subst y
    let F : G.Walk (cyc i) (cyc jn) := (cycSegWalk hc jn i).reverse
    have hFpath : F.IsPath := (cycSegWalk_isPath hc jn i).reverse
    have hFC : ∀ u ∈ F.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_reverse_tail_mem_Cmem hc jn i hu
    have hFnotH : ∀ u ∈ F.support, u ∉ H := by
      intro u hu
      apply cycSegWalk_support_not_mem_H hc hdisj jn i u
      simpa [F] using hu
    have hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
        pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ i := by
      intro t
      rw [show cyc t ∈ F.support.tail ↔
          pos a jn ≤ pos a t ∧ pos a t < pos a i from
        mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hpjn_le_pi]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, le_of_lt h2, fun ht => by
          rw [ht] at h2
          exact lt_irrefl _ h2⟩
      · rintro ⟨h1, h2, hne⟩
        refine ⟨h1, ?_⟩
        exact lt_of_le_of_ne h2 (fun he => hne (pos_injective a he))
    by_cases hb3 : pos a b = 3
    · let S : G.Walk (cyc (cPred b)) (cyc (cSucc a)) :=
        (cycSegWalk hc (cSucc a) (cPred b)).reverse
      have hSp : S.IsPath := (cycSegWalk_isPath hc (cSucc a) (cPred b)).reverse
      have hSC : ∀ u ∈ S.support.tail, Cmem cyc u := by
        intro u hu
        exact cycSegWalk_reverse_tail_mem_Cmem hc (cSucc a) (cPred b) hu
      have hSnotH : ∀ u ∈ S.support, u ∉ H := by
        intro u hu
        apply cycSegWalk_support_not_mem_H hc hdisj (cSucc a) (cPred b) u
        simpa [S] using hu
      have hStail : ∀ t : Fin L, cyc t ∈ S.support.tail ↔
          1 ≤ pos a t ∧ pos a t ≤ pos a b - 2 := by
        intro t
        have huv : pos a (cSucc a) ≤ pos a (cPred b) := by omega
        rw [show cyc t ∈ S.support.tail ↔
            pos a (cSucc a) ≤ pos a t ∧ pos a t < pos a (cPred b) from
          mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) huv]
        rw [hu1_pos, hw1_pos]
        omega
      exact lemma5_7_xu1_core hmax hconn hdisj hnext hnextj hi hja hji Bi S
        hSp hSC hSnotH hStail B F
        (Or.inr ⟨rfl, rfl⟩) hFpath hFC hFnotH hFtail hnextj.att_b
    · have hd4 : 4 ≤ pos a b := by omega
      obtain ⟨S, hSp, hSC, hSnotH, hSsup⟩ :=
        exists_shell_w1_all_inner_u1 hmax hconn hdisj hnext halpha B0 hd4
      have hStail : ∀ t : Fin L, cyc t ∈ S.support.tail ↔
          1 ≤ pos a t ∧ pos a t ≤ pos a b - 2 := by
        intro t
        have hstart : cyc (cPred b) ∉ S.support.tail := start_not_mem_tail hSp
        rw [mem_tail_iff_of_isPath hSp]
        constructor
        · rintro ⟨hmem, hne⟩
          have hs := (hSsup t).mp hmem
          rcases hs with h | h | h
          · exact absurd (by rw [h]) hne
          · have hloF : 1 ≤ fdist a t := le_trans (by decide : 1 ≤ 2) h.2.1
            have hhiF : fdist a t ≤ fdist a b - 2 := by
              have := h.2.2
              omega
            exact ⟨by simpa [pos] using hloF, by simpa [pos] using hhiF⟩
          · rw [h]
            exact ⟨by omega, by omega⟩
        · rintro ⟨hlo, hhi⟩
          have hloF : 1 ≤ fdist a t := by simpa [pos] using hlo
          have hhiF : fdist a t ≤ fdist a b - 2 := by simpa [pos] using hhi
          have hd4F : 4 ≤ fdist a b := by simpa [pos] using hd4
          have hne : cyc t ≠ cyc (cPred b) := by
            intro hEq
            have ht : t = cPred b := hcyc hEq
            have hp := congrArg (pos a) ht
            rw [hw1_pos] at hp
            omega
          refine ⟨(hSsup t).mpr ?_, hne⟩
          by_cases h1 : pos a t = 1
          · right; right
            apply pos_injective a
            rw [h1, hu1_pos]
          · right; left
            have h1F : fdist a t ≠ 1 := by
              intro hEq
              exact h1 (by simpa [pos] using hEq)
            exact ⟨hd4F, by omega, by omega⟩
      exact lemma5_7_xu1_core hmax hconn hdisj hnext hnextj hi hja hji Bi S
        hSp (fun u hu => hSC u (List.mem_of_mem_tail hu)) hSnotH hStail B F
        (Or.inr ⟨rfl, rfl⟩) hFpath hFC hFnotH hFtail hnextj.att_b

/-- Core of clause (7), interior `x`, with the `d ≥ 5` cycle-only shell. -/
lemma lemma5_7_interior6_core {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn i x y z : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hi : AttIdx G cyc H i) (hja : j ≠ a) (hji : pos a j < pos a i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (hx : InInner a b x)
    (Bi : Arc G cyc H (cyc (cSucc i)) (cyc (cPred jn)))
    (S : G.Walk (cyc (cSucc a)) (cyc x))
    (hSp : S.IsPath)
    (hSC : ∀ u ∈ S.support.tail, Cmem cyc u)
    (hSnotH : ∀ u ∈ S.support, u ∉ H)
    (hStail : ∀ t : Fin L, cyc t ∈ S.support.tail ↔
      2 ≤ pos a t ∧ pos a t ≤ pos a b - 1)
    (B : Arc G cyc H (cyc x) (cyc y))
    (F : G.Walk (cyc y) (cyc z))
    (hyz : (y = jn ∧ z = i) ∨ (y = i ∧ z = jn))
    (hFpath : F.IsPath)
    (hFC : ∀ u ∈ F.support.tail, Cmem cyc u)
    (hFnotH : ∀ u ∈ F.support, u ∉ H)
    (hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
      pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ y)
    (hzAtt : AttIdx G cyc H z) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd2 : 2 ≤ pos a b := by
    simpa [pos] using hnext.fdist_ge_two hmax hconn hdisj
  have hjb := att_pos_bounds_of_next hmax hconn hdisj hnext hnextj.att_a hja
  have hia : i ≠ a := by
    intro hEq
    subst i
    rw [pos_self a] at hji
    omega
  have hib := att_pos_bounds_of_next hmax hconn hdisj hnext hi hia
  obtain ⟨hjn_ne_a, hpj_lt_pjn, hpjn_le_pi⟩ :=
    next_att_pos_of_later hnext hnextj hi hji hja
  have hpj_ge : pos a b ≤ pos a j := hjb.1
  have hpi_le : pos a i ≤ L - 2 := hib.2
  have hjn_ne_b : jn ≠ b := IsNextAtt.att_b_ne_of_ne_att_a hnext hnextj hja
  have hu1_pos : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hwj_pos : pos a (cPred jn) = pos a jn - 1 := by
    simpa using pos_cPred_of_ne (base := a) (a := jn) hjn_ne_a.symm
  have hui_pos : pos a (cSucc i) = pos a i + 1 := by
    have hlt : pos a i + 1 < L := by
      have := pos_lt a i
      omega
    exact pos_cSucc_of_lt hL hlt
  have hpx_lo : 2 ≤ pos a x := by simpa [pos] using hx.2.1
  have hpx_hi : pos a x ≤ pos a b - 2 := by
    have hx2 := hx.2.2
    have hle : fdist a x ≤ fdist a b - 2 := by omega
    simpa [pos] using hle
  have hpy_ge : pos a jn ≤ pos a y := by
    rcases hyz with ⟨hy1, _⟩ | ⟨hy1, _⟩
    · rw [hy1]
    · rw [hy1]
      exact hpjn_le_pi
  have hpy_le : pos a y ≤ pos a i := by
    rcases hyz with ⟨hy1, _⟩ | ⟨hy1, _⟩
    · rw [hy1]
      exact hpjn_le_pi
    · rw [hy1]
  have hbz : b ≠ z := by
    rcases hyz with ⟨_, hz⟩ | ⟨_, hz⟩
    · rw [hz]
      intro hEq
      rw [← hEq] at hji
      have := hjb.1
      omega
    · rw [hz]
      exact hjn_ne_b.symm
  have hwy : cyc x ≠ cyc y := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    omega
  have huiy : cyc (cSucc i) ≠ cyc y := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hui_pos] at hp
    omega
  have hnu : cPred jn ≠ cSucc i := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hwj_pos, hui_pos] at hp
    omega
  have hwjui : cyc (cPred jn) ≠ cyc (cSucc i) := fun h => hnu (hcyc h)
  let W1 : G.Walk (cyc b) (cyc (cPred jn)) := cycSegWalk hc b (cPred jn)
  let W2 : G.Walk (cyc (cPred jn)) (cyc (cSucc i)) := Bi.symm.p
  let W3 : G.Walk (cyc (cSucc i)) (cyc (cSucc a)) :=
    cycSegWalk hc (cSucc i) (cSucc a)
  let W4 : G.Walk (cyc (cSucc a)) (cyc x) := S
  let W5 : G.Walk (cyc x) (cyc y) := B.p
  let W6 : G.Walk (cyc y) (cyc z) := F
  have hW1p : W1.IsPath := cycSegWalk_isPath hc b (cPred jn)
  have hW2p : W2.IsPath := Bi.symm.isPath
  have hW3p : W3.IsPath := cycSegWalk_isPath hc (cSucc i) (cSucc a)
  have hW4p : W4.IsPath := hSp
  have hW5p : W5.IsPath := B.isPath
  have hW6p : W6.IsPath := hFpath
  have hbwj : pos a b ≤ pos a (cPred jn) := by omega
  have hgt1 : pos a (cSucc a) < pos a (cSucc i) := by
    rw [hu1_pos, hui_pos]
    omega
  have hW1inf : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
      pos a b < pos a t ∧ pos a t ≤ pos a (cPred jn) := by
    intro t
    exact mem_cycSegWalk_tail_pos_of_le hc (base := a) hbwj
  have hW3inf : ∀ t : Fin L, cyc t ∈ W3.support.tail ↔
      pos a (cSucc i) < pos a t ∨ pos a t ≤ pos a (cSucc a) := by
    intro t
    exact mem_cycSegWalk_tail_pos_of_gt hc (base := a) hgt1
  have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u :=
    fun u hu => cycSegWalk_tail_mem_Cmem hc b (cPred jn) hu
  have hW3C : ∀ u ∈ W3.support.tail, Cmem cyc u :=
    fun u hu => cycSegWalk_tail_mem_Cmem hc (cSucc i) (cSucc a) hu
  have huiC : Cmem cyc (cyc (cSucc i)) := ⟨cSucc i, rfl⟩
  have hyC : Cmem cyc (cyc y) := ⟨y, rfl⟩
  have D12 : W1.support.tail.Disjoint W2.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C Bi.symm huiC hW1C ?_
    intro hm
    have hp := (hW1inf (cSucc i)).mp hm
    rw [hui_pos] at hp
    rw [hwj_pos] at hp
    omega
  have D13 : W1.support.tail.Disjoint W3.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hW3C ?_
    intro t h1 h3
    have p1 := (hW1inf t).mp h1
    have p3 := (hW3inf t).mp h3
    rw [hui_pos, hu1_pos] at p3
    rw [hwj_pos] at p1
    omega
  have D14 : W1.support.tail.Disjoint W4.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hSC ?_
    intro t h1 h4
    have p1 := (hW1inf t).mp h1
    have p4 := (hStail t).mp h4
    omega
  have D15 : W1.support.tail.Disjoint W5.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B hyC hW1C ?_
    intro hm
    have hp := (hW1inf y).mp hm
    rw [hwj_pos] at hp
    omega
  have D16 : W1.support.tail.Disjoint W6.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hFC ?_
    intro t h1 h6
    have p1 := (hW1inf t).mp h1
    have p6 := (hFtail t).mp h6
    rw [hwj_pos] at p1
    omega
  have D23 : W2.support.tail.Disjoint W3.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi.symm huiC hW3C ?_
    apply start_not_mem_tail hW3p
  have D24 : W2.support.tail.Disjoint W4.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi.symm huiC hSC ?_
    intro hm
    have hp := (hStail (cSucc i)).mp hm
    rw [hui_pos] at hp
    omega
  have D25 : W2.support.tail.Disjoint W5.support.tail := by
    refine arc_tail_disjoint_of_no_share_interior Bi.symm B huiC hyC ?_ ?_
    · intro hEq
      exact huiy (by simpa using hEq)
    · intro z hz2 hz2wj hz2ui hz5 hz5x hz5y
      have hzBi : z ∈ Bi.p.support := by simpa [Arc.symm] using hz2
      have hwj_mem : cyc (cPred jn) ∈ WPred G cyc H :=
        mem_WPred.mpr ⟨jn, hnextj.att_b, rfl⟩
      have hwj_ne_w1 : cyc (cPred jn) ≠ cyc (cPred b) := by
        intro hEq
        apply hjn_ne_b
        apply cPred_injective'
        exact hcyc hEq
      have hC : Arc G cyc H (cyc x) (cyc (cPred jn)) :=
        arc_between_starts_of_share_interior B Bi.symm
          hz5 hz5x hz5y hz2 hz2wj hz2ui
      exact no_arc_inner_to_WPred_other hmax hconn hdisj hnext halpha B0 hx
        hwj_mem hwj_ne_w1 hC
  have D26 : W2.support.tail.Disjoint W6.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi.symm huiC hFC ?_
    intro hm
    have p6 := (hFtail (cSucc i)).mp hm
    rw [hui_pos] at p6
    omega
  have D34 : W3.support.tail.Disjoint W4.support.tail := by
    refine cycle_walk_tails_disjoint_of hW3C hSC ?_
    intro t h3 h4
    have p3 := (hW3inf t).mp h3
    have p4 := (hStail t).mp h4
    rw [hui_pos, hu1_pos] at p3
    omega
  have D35 : W3.support.tail.Disjoint W5.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B hyC hW3C ?_
    intro hm
    have p3 := (hW3inf y).mp hm
    rw [hui_pos, hu1_pos] at p3
    omega
  have D36 : W3.support.tail.Disjoint W6.support.tail := by
    refine cycle_walk_tails_disjoint_of hW3C hFC ?_
    intro t h3 h6
    have p3 := (hW3inf t).mp h3
    have p6 := (hFtail t).mp h6
    rw [hui_pos, hu1_pos] at p3
    omega
  have D45 : W4.support.tail.Disjoint W5.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B hyC hSC ?_
    intro hm
    have p4 := (hStail y).mp hm
    omega
  have D46 : W4.support.tail.Disjoint W6.support.tail := by
    refine cycle_walk_tails_disjoint_of hSC hFC ?_
    intro t h4 h6
    have p4 := (hStail t).mp h4
    have p6 := (hFtail t).mp h6
    omega
  have D56 : W5.support.tail.Disjoint W6.support.tail := by
    refine arc_tail_disjoint_of_tail_C B hyC hFC ?_
    exact start_not_mem_tail hFpath
  let C : Chain V G (cyc b) (cyc z) :=
    Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
      (Chain.cons W5 (Chain.cons W6
        (Chain.nil (G := G) (cyc z)))))))
  have hAll : C.AllPath :=
    ⟨hW1p, hW2p, hW3p, hW4p, hW5p, hW6p, trivial⟩
  have hPair : C.PairTail :=
    chain6_pairTail W1 W2 W3 W4 W5 W6
      D12 D13 D14 D15 D16 D23 D24 D25 D26 D34 D35 D36 D45 D46 D56
  have hmem2 : cyc (cSucc i) ∈ W2.support.tail :=
    arc_end_mem_tail Bi.symm (by simpa [Arc.symm] using hwjui)
  have hsnot : cyc b ∉ C.tails.flatten := by
    intro hm
    rw [mem_tails6_iff] at hm
    rcases hm with h1 | hrest
    · have hp := (hW1inf b).mp h1
      omega
    rcases hrest with h2 | hrest
    · have hEq := arc_reverse_Cmem_of_mem_tail Bi huiC h2 ⟨b, rfl⟩
      have hp := congrArg (pos a) (hcyc hEq)
      rw [hui_pos] at hp
      omega
    rcases hrest with h3 | hrest
    · have hp := (hW3inf b).mp h3
      rw [hui_pos, hu1_pos] at hp
      omega
    rcases hrest with h4 | hrest
    · have hp := (hStail b).mp h4
      omega
    rcases hrest with h5 | h6
    · have hEq := arc_Cmem_of_mem_tail B hyC h5 ⟨b, rfl⟩
      have hp := congrArg (pos a) (hcyc hEq)
      omega
    · have hp := (hFtail b).mp h6
      omega
  have hcover : ∀ t : Fin L, cyc t = cyc b ∨ cyc t ∈ C.tails.flatten := by
    intro t
    by_cases htb : t = b
    · left
      rw [htb]
    · right
      rw [mem_tails6_iff]
      have hpt_ne : pos a t ≠ pos a b := fun hp => htb (pos_injective a hp)
      by_cases hlow : pos a t ≤ pos a b - 1
      · by_cases h1 : pos a t ≤ 1
        · refine Or.inr (Or.inr (Or.inl ?_))
          rw [hW3inf t]
          exact Or.inr (by rwa [hu1_pos])
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          rw [hStail t]
          omega
      · have hge_b : pos a b ≤ pos a t := by omega
        have hgt_b : pos a b < pos a t := lt_of_le_of_ne hge_b (Ne.symm hpt_ne)
        by_cases hW1le : pos a t ≤ pos a (cPred jn)
        · refine Or.inl ?_
          rw [hW1inf t]
          exact ⟨hgt_b, hW1le⟩
        · have hlt_wj : pos a (cPred jn) < pos a t := lt_of_not_ge hW1le
          have hge_q : pos a jn ≤ pos a t := by
            rw [hwj_pos] at hlt_wj
            omega
          by_cases hle_r : pos a t ≤ pos a i
          · by_cases hty : t = y
            · have hmemB : cyc y ∈ W5.support.tail :=
                arc_end_mem_tail B hwy
              rw [hty]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmemB))))
            · have hmemF : cyc t ∈ W6.support.tail :=
                (hFtail t).mpr ⟨hge_q, hle_r, hty⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmemF))))
          · have hgt_r : pos a i < pos a t := lt_of_not_ge hle_r
            by_cases hui_eq : pos a t = pos a (cSucc i)
            · have hui_t : t = cSucc i := pos_injective a (by
                rw [hui_eq, hui_pos])
              rw [hui_t]
              exact Or.inr (Or.inl hmem2)
            · have hgt_ui : pos a (cSucc i) < pos a t := by
                rw [hui_pos]
                omega
              refine Or.inr (Or.inr (Or.inl ?_))
              rw [hW3inf t]
              exact Or.inl hgt_ui
  have hnoH : ∀ u, u = cyc b ∨ u ∈ C.tails.flatten → u ∉ H := by
    intro u hu huH
    rcases hu with hu | hu
    · rw [hu] at huH
      exact hdisj (cyc b) huH b rfl
    · rw [mem_tails6_iff] at hu
      rcases hu with h1 | hrest
      · exact cycSegWalk_support_not_mem_H hc hdisj b (cPred jn) u
          (List.mem_of_mem_tail h1) huH
      rcases hrest with h2 | hrest
      · exact arc_support_not_mem_H_of_cycle_endpoints Bi.symm
          ⟨cPred jn, rfl⟩ ⟨cSucc i, rfl⟩ hdisj u
          (List.mem_of_mem_tail h2) huH
      rcases hrest with h3 | hrest
      · apply cycSegWalk_support_not_mem_H hc hdisj (cSucc i) (cSucc a) u
        · simpa [W3] using List.mem_of_mem_tail h3
        · exact huH
      rcases hrest with h4 | hrest
      · exact hSnotH u (List.mem_of_mem_tail h4) huH
      rcases hrest with h5 | h6
      · exact arc_support_not_mem_H_of_cycle_endpoints B
          ⟨x, rfl⟩ ⟨y, rfl⟩ hdisj u
          (List.mem_of_mem_tail h5) huH
      · exact hFnotH u (List.mem_of_mem_tail h6) huH
  exact false_of_spanning_chain hmax hconn hdisj hnext.att_b hzAtt hbz C
    hAll hPair hsnot hcover hnoH

/-- Clause (7), interior `x`, case `d ≥ 5`. -/
lemma lemma5_7_interior_d5 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn i x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hi : AttIdx G cyc H i) (hja : j ≠ a) (hji : pos a j < pos a i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (hx : InInner a b x) (hd5 : 5 ≤ pos a b)
    (Bi : Arc G cyc H (cyc (cSucc i)) (cyc (cPred jn)))
    (B : Arc G cyc H (cyc x) (cyc y))
    (hy : y = jn ∨ y = i) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hu1_pos : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 := by
    simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hpx_lo : 2 ≤ pos a x := by simpa [pos] using hx.2.1
  have hpx_hi : pos a x ≤ pos a b - 2 := by
    have hx2 := hx.2.2
    have hle : fdist a x ≤ fdist a b - 2 := by omega
    simpa [pos] using hle
  obtain ⟨S, hSp, hSC, hSnotH, hSsup⟩ :=
    exists_shell_u1_others_w1_to_x hmax hconn hdisj hnext halpha B0 hx hd5
  have hStail : ∀ t : Fin L, cyc t ∈ S.support.tail ↔
      2 ≤ pos a t ∧ pos a t ≤ pos a b - 1 := by
    intro t
    rw [mem_tail_iff_of_isPath hSp]
    constructor
    · rintro ⟨hmem, hne⟩
      have hs := (hSsup t).mp hmem
      have hneIdx : t ≠ cSucc a := by
        intro hEq
        apply hne
        rw [hEq]
      rcases hs with h | h | h | h
      · exact absurd h hneIdx
      · have hlo : 2 ≤ pos a t := by simpa [pos] using h.1.2.1
        have hhi : pos a t ≤ pos a b - 1 := by
          have h2 := h.1.2.2
          have hle : fdist a t ≤ fdist a b - 2 := by omega
          have hleP : pos a t ≤ pos a b - 2 := by simpa [pos] using hle
          omega
        exact ⟨hlo, hhi⟩
      · rw [h]
        exact ⟨by omega, by omega⟩
      · rw [h]
        exact ⟨hpx_lo, by omega⟩
    · rintro ⟨hlo, hhi⟩
      have hne : cyc t ≠ cyc (cSucc a) := by
        intro hEq
        have ht : t = cSucc a := hcyc hEq
        have hp := congrArg (pos a) ht
        rw [hu1_pos] at hp
        omega
      refine ⟨(hSsup t).mpr ?_, hne⟩
      by_cases htw1 : pos a t = pos a b - 1
      · right; right; left
        apply pos_injective a
        rw [htw1, hw1_pos]
      · by_cases htx : t = x
        · right; right; right
          exact htx
        · right; left
          refine ⟨?_, htx⟩
          refine ⟨hx.1, ?_, ?_⟩
          · simpa [pos] using hlo
          · have hhi2 : pos a t ≤ pos a b - 2 := by omega
            have h1 : fdist a t = pos a t := rfl
            have h2 : fdist a b = pos a b := rfl
            omega
  rcases hy with hy | hy
  · subst y
    let F : G.Walk (cyc jn) (cyc i) := cycSegWalk hc jn i
    have hpjn_le_pi : pos a jn ≤ pos a i := by
      have := next_att_pos_of_later hnext hnextj hi hji hja
      exact this.2.2
    have hFpath : F.IsPath := cycSegWalk_isPath hc jn i
    have hFC : ∀ u ∈ F.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_tail_mem_Cmem hc jn i hu
    have hFnotH : ∀ u ∈ F.support, u ∉ H := by
      intro u hu
      exact cycSegWalk_support_not_mem_H hc hdisj jn i u hu
    have hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
        pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ jn := by
      intro t
      rw [show cyc t ∈ F.support.tail ↔
          pos a jn < pos a t ∧ pos a t ≤ pos a i from
        mem_cycSegWalk_tail_pos_of_le hc (base := a) hpjn_le_pi]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨le_of_lt h1, h2, fun ht => by
          rw [ht] at h1
          exact lt_irrefl _ h1⟩
      · rintro ⟨h1, h2, hne⟩
        refine ⟨?_, h2⟩
        exact lt_of_le_of_ne h1 (fun he => hne (pos_injective a he).symm)
    exact lemma5_7_interior6_core hmax hconn hdisj hnext hnextj hi hja hji halpha
      B0 hx Bi S hSp (fun u hu => hSC u (List.mem_of_mem_tail hu)) hSnotH hStail
      B F (Or.inl ⟨rfl, rfl⟩) hFpath hFC hFnotH hFtail hi
  · subst y
    let F : G.Walk (cyc i) (cyc jn) := (cycSegWalk hc jn i).reverse
    have hpjn_le_pi : pos a jn ≤ pos a i := by
      have := next_att_pos_of_later hnext hnextj hi hji hja
      exact this.2.2
    have hFpath : F.IsPath := (cycSegWalk_isPath hc jn i).reverse
    have hFC : ∀ u ∈ F.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_reverse_tail_mem_Cmem hc jn i hu
    have hFnotH : ∀ u ∈ F.support, u ∉ H := by
      intro u hu
      apply cycSegWalk_support_not_mem_H hc hdisj jn i u
      simpa [F] using hu
    have hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
        pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ i := by
      intro t
      rw [show cyc t ∈ F.support.tail ↔
          pos a jn ≤ pos a t ∧ pos a t < pos a i from
        mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hpjn_le_pi]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, le_of_lt h2, fun ht => by
          rw [ht] at h2
          exact lt_irrefl _ h2⟩
      · rintro ⟨h1, h2, hne⟩
        refine ⟨h1, ?_⟩
        exact lt_of_le_of_ne h2 (fun he => hne (pos_injective a he))
    exact lemma5_7_interior6_core hmax hconn hdisj hnext hnextj hi hja hji halpha
      B0 hx Bi S hSp (fun u hu => hSC u (List.mem_of_mem_tail hu)) hSnotH hStail
      B F (Or.inr ⟨rfl, rfl⟩) hFpath hFC hFnotH hFtail hnextj.att_b

/-- Core of clause (7), interior `x`, case `d = 4`. -/
lemma lemma5_7_interior4_core {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn i x y z : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hi : AttIdx G cyc H i) (hja : j ≠ a) (hji : pos a j < pos a i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (hx : InInner a b x) (hb4 : pos a b = 4)
    (Bi : Arc G cyc H (cyc (cSucc i)) (cyc (cPred jn)))
    (B : Arc G cyc H (cyc x) (cyc y))
    (F : G.Walk (cyc y) (cyc z))
    (hyz : (y = jn ∧ z = i) ∨ (y = i ∧ z = jn))
    (hFpath : F.IsPath)
    (hFC : ∀ u ∈ F.support.tail, Cmem cyc u)
    (hFnotH : ∀ u ∈ F.support, u ∉ H)
    (hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
      pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ y)
    (hzAtt : AttIdx G cyc H z) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd2 : 2 ≤ pos a b := by
    simpa [pos] using hnext.fdist_ge_two hmax hconn hdisj
  have hjb := att_pos_bounds_of_next hmax hconn hdisj hnext hnextj.att_a hja
  have hia : i ≠ a := by
    intro hEq
    subst i
    rw [pos_self a] at hji
    omega
  have hib := att_pos_bounds_of_next hmax hconn hdisj hnext hi hia
  obtain ⟨hjn_ne_a, hpj_lt_pjn, hpjn_le_pi⟩ :=
    next_att_pos_of_later hnext hnextj hi hji hja
  have hpj_ge : pos a b ≤ pos a j := hjb.1
  have hpi_le : pos a i ≤ L - 2 := hib.2
  have hjn_ne_b : jn ≠ b := IsNextAtt.att_b_ne_of_ne_att_a hnext hnextj hja
  have hu1_pos : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hwj_pos : pos a (cPred jn) = pos a jn - 1 := by
    simpa using pos_cPred_of_ne (base := a) (a := jn) hjn_ne_a.symm
  have hui_pos : pos a (cSucc i) = pos a i + 1 := by
    have hlt : pos a i + 1 < L := by
      have := pos_lt a i
      omega
    exact pos_cSucc_of_lt hL hlt
  have hpx_lo : 2 ≤ pos a x := by simpa [pos] using hx.2.1
  have hpx_hi : pos a x ≤ pos a b - 2 := by
    have hx2 := hx.2.2
    have hle : fdist a x ≤ fdist a b - 2 := by omega
    simpa [pos] using hle
  have hpx2 : pos a x = 2 := by omega
  have hxeq : x = cSucc (cSucc a) := by
    apply pos_injective a
    have hpos1 : pos a (cSucc a) = 1 := hu1_pos
    have hpos2 : pos a (cSucc (cSucc a)) = pos a (cSucc a) + 1 := by
      apply pos_cSucc_of_lt hL
      omega
    rw [hpos2, hpos1, hpx2]
  have hpy_ge : pos a jn ≤ pos a y := by
    rcases hyz with ⟨hy1, _⟩ | ⟨hy1, _⟩
    · rw [hy1]
    · rw [hy1]
      exact hpjn_le_pi
  have hpy_le : pos a y ≤ pos a i := by
    rcases hyz with ⟨hy1, _⟩ | ⟨hy1, _⟩
    · rw [hy1]
      exact hpjn_le_pi
    · rw [hy1]
  have hbz : b ≠ z := by
    rcases hyz with ⟨_, hz⟩ | ⟨_, hz⟩
    · rw [hz]
      intro hEq
      rw [← hEq] at hji
      have := hjb.1
      omega
    · rw [hz]
      exact hjn_ne_b.symm
  have hwy : cyc x ≠ cyc y := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    omega
  have huiy : cyc (cSucc i) ≠ cyc y := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hui_pos] at hp
    omega
  have hw1x : cyc (cPred b) ≠ cyc x := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hw1_pos, hpx2] at hp
    omega
  have hw1y : cyc (cPred b) ≠ cyc y := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hw1_pos] at hp
    omega
  have hw1ui : cyc (cPred b) ≠ cyc (cSucc i) := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hw1_pos, hui_pos] at hp
    omega
  have hnu : cPred jn ≠ cSucc i := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hwj_pos, hui_pos] at hp
    omega
  have hwjui : cyc (cPred jn) ≠ cyc (cSucc i) := fun h => hnu (hcyc h)
  have hwj_x : cyc (cPred jn) ≠ cyc x := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hwj_pos, hpx2] at hp
    omega
  have hw1u1ne : cyc (cPred b) ≠ cyc (cSucc a) := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hw1_pos, hu1_pos] at hp
    omega
  have hux : cyc (cSucc a) ≠ cyc x := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hu1_pos, hpx2] at hp
    omega
  have hui : cSucc i ≠ x := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hui_pos, hpx2] at hp
    omega
  let E : Arc G cyc H (cyc (cPred b)) (cyc x) :=
    Arc.of_adj (adj_w1_inner hmax hconn hdisj hnext halpha B0 hx)
  have hEtail : E.p.support.tail = [cyc x] := by
    simp [E, Arc.of_adj, Walk.support_cons, Walk.support_nil]
  have hEC : ∀ u ∈ E.p.support.tail, Cmem cyc u := by
    intro u hu
    rw [hEtail] at hu
    rw [List.mem_singleton] at hu
    rw [hu]
    exact ⟨x, rfl⟩
  have hxE : cyc x ∈ E.p.support.tail := by
    rw [hEtail]
    simp
  let W1 : G.Walk (cyc b) (cyc (cPred jn)) := cycSegWalk hc b (cPred jn)
  let W2 : G.Walk (cyc (cPred jn)) (cyc (cSucc i)) := Bi.symm.p
  let W3 : G.Walk (cyc (cSucc i)) (cyc (cSucc a)) :=
    cycSegWalk hc (cSucc i) (cSucc a)
  let W4 : G.Walk (cyc (cSucc a)) (cyc (cPred b)) := B0.p
  let W5 : G.Walk (cyc (cPred b)) (cyc x) := E.p
  let W6 : G.Walk (cyc x) (cyc y) := B.p
  let W7 : G.Walk (cyc y) (cyc z) := F
  have hW1p : W1.IsPath := cycSegWalk_isPath hc b (cPred jn)
  have hW2p : W2.IsPath := Bi.symm.isPath
  have hW3p : W3.IsPath := cycSegWalk_isPath hc (cSucc i) (cSucc a)
  have hW4p : W4.IsPath := B0.isPath
  have hW5p : W5.IsPath := E.isPath
  have hW6p : W6.IsPath := B.isPath
  have hW7p : W7.IsPath := hFpath
  have hbwj : pos a b ≤ pos a (cPred jn) := by omega
  have hgt1 : pos a (cSucc a) < pos a (cSucc i) := by
    rw [hu1_pos, hui_pos]
    omega
  have hW1inf : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
      pos a b < pos a t ∧ pos a t ≤ pos a (cPred jn) := by
    intro t
    exact mem_cycSegWalk_tail_pos_of_le hc (base := a) hbwj
  have hW3inf : ∀ t : Fin L, cyc t ∈ W3.support.tail ↔
      pos a (cSucc i) < pos a t ∨ pos a t ≤ pos a (cSucc a) := by
    intro t
    exact mem_cycSegWalk_tail_pos_of_gt hc (base := a) hgt1
  have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u :=
    fun u hu => cycSegWalk_tail_mem_Cmem hc b (cPred jn) hu
  have hW3C : ∀ u ∈ W3.support.tail, Cmem cyc u :=
    fun u hu => cycSegWalk_tail_mem_Cmem hc (cSucc i) (cSucc a) hu
  have huiC : Cmem cyc (cyc (cSucc i)) := ⟨cSucc i, rfl⟩
  have hxC : Cmem cyc (cyc x) := ⟨x, rfl⟩
  have hyC : Cmem cyc (cyc y) := ⟨y, rfl⟩
  have hw1C : Cmem cyc (cyc (cPred b)) := ⟨cPred b, rfl⟩
  have hmem4w : cyc (cPred b) ∈ W4.support.tail :=
    arc_end_mem_tail B0 (fun h => hw1u1ne h.symm)
  have D12 : W1.support.tail.Disjoint W2.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C Bi.symm huiC hW1C ?_
    intro hm
    have hp := (hW1inf (cSucc i)).mp hm
    rw [hui_pos] at hp
    rw [hwj_pos] at hp
    omega
  have D13 : W1.support.tail.Disjoint W3.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hW3C ?_
    intro t h1 h3
    have p1 := (hW1inf t).mp h1
    have p3 := (hW3inf t).mp h3
    rw [hui_pos, hu1_pos] at p3
    rw [hwj_pos] at p1
    omega
  have D14 : W1.support.tail.Disjoint W4.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B0 hw1C hW1C ?_
    intro hm
    have hp := (hW1inf (cPred b)).mp hm
    rw [hw1_pos] at hp
    omega
  have D15 : W1.support.tail.Disjoint W5.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C E hxC hW1C ?_
    intro hm
    have hp := (hW1inf x).mp hm
    omega
  have D16 : W1.support.tail.Disjoint W6.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B hyC hW1C ?_
    intro hm
    have hp := (hW1inf y).mp hm
    rw [hwj_pos] at hp
    omega
  have D17 : W1.support.tail.Disjoint W7.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hFC ?_
    intro t h1 h7
    have p1 := (hW1inf t).mp h1
    have p7 := (hFtail t).mp h7
    rw [hwj_pos] at p1
    omega
  have D23 : W2.support.tail.Disjoint W3.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi.symm huiC hW3C ?_
    apply start_not_mem_tail hW3p
  have D24 : W2.support.tail.Disjoint W4.support.tail := by
    refine arc_tail_disjoint_of_no_share_interior Bi.symm B0 huiC hw1C ?_ ?_
    · intro hEq
      exact hw1ui (hEq.symm ▸ rfl)
    · intro z hz2 hz2wj hz2ui hz4 hz4u1 hz4w1
      have hzBi : z ∈ Bi.p.support := by simpa [Arc.symm] using hz2
      exact shared_interior_false_of_USucc_starts hmax hconn hdisj hia.symm
        hnext.att_a hi B0 Bi hz4 hz4u1 hz4w1 hzBi hz2ui hz2wj
  have D25 : W2.support.tail.Disjoint W5.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi.symm huiC hEC ?_
    intro hm
    rw [hEtail] at hm
    rw [List.mem_singleton] at hm
    apply hui
    apply hcyc
    exact hm
  have D26 : W2.support.tail.Disjoint W6.support.tail := by
    refine arc_tail_disjoint_of_no_share_interior Bi.symm B huiC hyC ?_ ?_
    · intro hEq
      exact huiy (by simpa using hEq)
    · intro z hz2 hz2wj hz2ui hz6 hz6x hz6y
      have hzBi : z ∈ Bi.p.support := by simpa [Arc.symm] using hz2
      have hwj_mem : cyc (cPred jn) ∈ WPred G cyc H :=
        mem_WPred.mpr ⟨jn, hnextj.att_b, rfl⟩
      have hwj_ne_w1 : cyc (cPred jn) ≠ cyc (cPred b) := by
        intro hEq
        apply hjn_ne_b
        apply cPred_injective'
        exact hcyc hEq
      have hC : Arc G cyc H (cyc x) (cyc (cPred jn)) :=
        arc_between_starts_of_share_interior B Bi.symm
          hz6 hz6x hz6y hz2 hz2wj hz2ui
      exact no_arc_inner_to_WPred_other hmax hconn hdisj hnext halpha B0 hx
        hwj_mem hwj_ne_w1 hC
  have D27 : W2.support.tail.Disjoint W7.support.tail := by
    refine arc_tail_disjoint_of_tail_C Bi.symm huiC hFC ?_
    intro hm
    have p7 := (hFtail (cSucc i)).mp hm
    rw [hui_pos] at p7
    omega
  have D34 : W3.support.tail.Disjoint W4.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B0 hw1C hW3C ?_
    intro hm
    have p3 := (hW3inf (cPred b)).mp hm
    rw [hw1_pos, hui_pos, hu1_pos] at p3
    omega
  have D35 : W3.support.tail.Disjoint W5.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C E hxC hW3C ?_
    intro hm
    have p3 := (hW3inf x).mp hm
    rw [hui_pos, hu1_pos] at p3
    omega
  have D36 : W3.support.tail.Disjoint W6.support.tail := by
    apply list_disjoint_symm
    refine arc_tail_disjoint_of_tail_C B hyC hW3C ?_
    intro hm
    have p3 := (hW3inf y).mp hm
    rw [hui_pos, hu1_pos] at p3
    omega
  have D37 : W3.support.tail.Disjoint W7.support.tail := by
    refine cycle_walk_tails_disjoint_of hW3C hFC ?_
    intro t h3 h7
    have p3 := (hW3inf t).mp h3
    have p7 := (hFtail t).mp h7
    rw [hui_pos, hu1_pos] at p3
    omega
  have D45 : W4.support.tail.Disjoint W5.support.tail := by
    refine arc_tail_disjoint_of_tail_C B0 hw1C hEC ?_
    intro hm
    rw [hEtail] at hm
    rw [List.mem_singleton] at hm
    exact hw1x hm
  have D47 : W4.support.tail.Disjoint W7.support.tail := by
    refine arc_tail_disjoint_of_tail_C B0 hw1C hFC ?_
    intro hm
    have p7 := (hFtail (cPred b)).mp hm
    rw [hw1_pos] at p7
    omega
  have D56 : W5.support.tail.Disjoint W6.support.tail := by
    rw [List.disjoint_left]
    intro z hz5 hz6
    have hzx : z = cyc x := by
      have := hz5
      rw [show W5.support.tail = [cyc x] from hEtail] at this
      simpa using this
    exact start_not_mem_tail B.isPath (hzx ▸ hz6)
  have D57 : W5.support.tail.Disjoint W7.support.tail := by
    refine arc_tail_disjoint_of_tail_C E hxC hFC ?_
    intro hm
    have p7 := (hFtail x).mp hm
    omega
  have D67 : W6.support.tail.Disjoint W7.support.tail := by
    refine arc_tail_disjoint_of_tail_C B hyC hFC ?_
    exact start_not_mem_tail hFpath
  let C : Chain V G (cyc b) (cyc z) :=
    Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
      (Chain.cons W5 (Chain.cons W6 (Chain.cons W7
        (Chain.nil (G := G) (cyc z))))))))
  have hAll : C.AllPath :=
    ⟨hW1p, hW2p, hW3p, hW4p, hW5p, hW6p, hW7p, trivial⟩
  have hmem2 : cyc (cSucc i) ∈ W2.support.tail :=
    arc_end_mem_tail Bi.symm (by simpa [Arc.symm] using hwjui)
  have hsnot : cyc b ∉ C.tails.flatten := by
    intro hm
    rw [mem_tails7_iff] at hm
    rcases hm with h1 | hrest
    · have hp := (hW1inf b).mp h1
      omega
    rcases hrest with h2 | hrest
    · have hEq := arc_reverse_Cmem_of_mem_tail Bi huiC h2 ⟨b, rfl⟩
      have hp := congrArg (pos a) (hcyc hEq)
      rw [hui_pos] at hp
      omega
    rcases hrest with h3 | hrest
    · have hp := (hW3inf b).mp h3
      rw [hui_pos, hu1_pos] at hp
      omega
    rcases hrest with h4 | hrest
    · have hEq := arc_Cmem_of_mem_tail B0 hw1C h4 ⟨b, rfl⟩
      have hp := congrArg (pos a) (hcyc hEq)
      rw [hw1_pos] at hp
      omega
    rcases hrest with h5 | hrest
    · have hEq := arc_Cmem_of_mem_tail E hxC h5 ⟨b, rfl⟩
      have hp := congrArg (pos a) (hcyc hEq)
      rw [hpx2] at hp
      omega
    rcases hrest with h6 | h7
    · have hEq := arc_Cmem_of_mem_tail B hyC h6 ⟨b, rfl⟩
      have hp := congrArg (pos a) (hcyc hEq)
      omega
    · have hp := (hFtail b).mp h7
      omega
  have hcover : ∀ t : Fin L, cyc t = cyc b ∨ cyc t ∈ C.tails.flatten := by
    intro t
    by_cases htb : t = b
    · left
      rw [htb]
    · right
      rw [mem_tails7_iff]
      have hpt_ne : pos a t ≠ pos a b := fun hp => htb (pos_injective a hp)
      by_cases hlow : pos a t ≤ 1
      · refine Or.inr (Or.inr (Or.inl ?_))
        rw [hW3inf t]
        exact Or.inr (by rwa [hu1_pos])
      · by_cases hlt_b : pos a t < pos a b
        · by_cases hp3 : pos a t = pos a (cPred b)
          · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
            have ht : t = cPred b := pos_injective a (by
              rw [hp3, hw1_pos])
            rw [ht]
            exact hmem4w
          · have hpt2 : pos a t = 2 := by
              rw [hw1_pos, hb4] at hp3
              omega
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
            have ht : t = x := pos_injective a (by rw [hpt2, hpx2])
            rw [ht]
            exact hxE
        · have hge_b : pos a b ≤ pos a t := by omega
          have hgt_b : pos a b < pos a t := lt_of_le_of_ne hge_b (Ne.symm hpt_ne)
          by_cases hW1le : pos a t ≤ pos a (cPred jn)
          · refine Or.inl ?_
            rw [hW1inf t]
            exact ⟨hgt_b, hW1le⟩
          · have hlt_wj : pos a (cPred jn) < pos a t := lt_of_not_ge hW1le
            have hge_q : pos a jn ≤ pos a t := by
              rw [hwj_pos] at hlt_wj
              omega
            by_cases hle_r : pos a t ≤ pos a i
            · by_cases hty : t = y
              · have hmemB : cyc y ∈ W6.support.tail :=
                  arc_end_mem_tail B hwy
                rw [hty]
                exact Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl hmemB)))))
              · have hmemF : cyc t ∈ W7.support.tail :=
                  (hFtail t).mpr ⟨hge_q, hle_r, hty⟩
                exact Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr hmemF)))))
            · have hgt_r : pos a i < pos a t := lt_of_not_ge hle_r
              by_cases hui_eq : pos a t = pos a (cSucc i)
              · have hui_t : t = cSucc i := pos_injective a (by
                  rw [hui_eq, hui_pos])
                rw [hui_t]
                exact Or.inr (Or.inl hmem2)
              · have hgt_ui : pos a (cSucc i) < pos a t := by
                  rw [hui_pos]
                  omega
                refine Or.inr (Or.inr (Or.inl ?_))
                rw [hW3inf t]
                exact Or.inl hgt_ui
  have hnoH : ∀ u, u = cyc b ∨ u ∈ C.tails.flatten → u ∉ H := by
    intro u hu huH
    rcases hu with hu | hu
    · rw [hu] at huH
      exact hdisj (cyc b) huH b rfl
    · rw [mem_tails7_iff] at hu
      rcases hu with h1 | hrest
      · exact cycSegWalk_support_not_mem_H hc hdisj b (cPred jn) u
          (List.mem_of_mem_tail h1) huH
      rcases hrest with h2 | hrest
      · exact arc_support_not_mem_H_of_cycle_endpoints Bi.symm
          ⟨cPred jn, rfl⟩ ⟨cSucc i, rfl⟩ hdisj u
          (List.mem_of_mem_tail h2) huH
      rcases hrest with h3 | hrest
      · apply cycSegWalk_support_not_mem_H hc hdisj (cSucc i) (cSucc a) u
        · simpa [W3] using List.mem_of_mem_tail h3
        · exact huH
      rcases hrest with h4 | hrest
      · exact arc_support_not_mem_H_of_cycle_endpoints B0
          ⟨cSucc a, rfl⟩ ⟨cPred b, rfl⟩ hdisj u
          (List.mem_of_mem_tail h4) huH
      rcases hrest with h5 | hrest
      · exact arc_support_not_mem_H_of_cycle_endpoints E
          ⟨cPred b, rfl⟩ ⟨x, rfl⟩ hdisj u
          (List.mem_of_mem_tail h5) huH
      rcases hrest with h6 | h7
      · exact arc_support_not_mem_H_of_cycle_endpoints B
          ⟨x, rfl⟩ ⟨y, rfl⟩ hdisj u
          (List.mem_of_mem_tail h6) huH
      · exact hFnotH u (List.mem_of_mem_tail h7) huH
  subst x
  have D46 : W4.support.tail.Disjoint W6.support.tail := by
    refine arc_tail_disjoint_of_no_share_interior B0 B hw1C hyC ?_ ?_
    · exact hw1y
    · intro z hz4 hz4u1 hz4w1 hz6 hz6x hz6y
      exact shared_interior_false_of_consec_starts hmax (i := cSucc a) B0 B
        hz4 hz4u1 hz4w1 hz6 hz6x hz6y
  have hPair : C.PairTail :=
    chain7_pairTail W1 W2 W3 W4 W5 W6 W7
      D12 D13 D14 D15 D16 D17 D23 D24 D25 D26 D27
      D34 D35 D36 D37 D45 D46 D47 D56 D57 D67
  exact false_of_spanning_chain hmax hconn hdisj hnext.att_b hzAtt hbz C
    hAll hPair hsnot hcover hnoH

/-- Clause (7), any interior `x`. -/
lemma lemma5_7_interior {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn i x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hi : AttIdx G cyc H i) (hja : j ≠ a) (hji : pos a j < pos a i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (hx : InInner a b x)
    (Bi : Arc G cyc H (cyc (cSucc i)) (cyc (cPred jn)))
    (B : Arc G cyc H (cyc x) (cyc y))
    (hy : y = jn ∨ y = i) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hpjn_le_pi : pos a jn ≤ pos a i := by
    have := next_att_pos_of_later hnext hnextj hi hji hja
    exact this.2.2
  have hpb_ge4 : 4 ≤ pos a b := by
    have := hx.1
    have hle : 4 ≤ fdist a b := this
    simpa [pos] using hle
  rcases hy with hy | hy
  · subst y
    let F : G.Walk (cyc jn) (cyc i) := cycSegWalk hc jn i
    have hFpath : F.IsPath := cycSegWalk_isPath hc jn i
    have hFC : ∀ u ∈ F.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_tail_mem_Cmem hc jn i hu
    have hFnotH : ∀ u ∈ F.support, u ∉ H := by
      intro u hu
      exact cycSegWalk_support_not_mem_H hc hdisj jn i u hu
    have hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
        pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ jn := by
      intro t
      rw [show cyc t ∈ F.support.tail ↔
          pos a jn < pos a t ∧ pos a t ≤ pos a i from
        mem_cycSegWalk_tail_pos_of_le hc (base := a) hpjn_le_pi]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨le_of_lt h1, h2, fun ht => by
          rw [ht] at h1
          exact lt_irrefl _ h1⟩
      · rintro ⟨h1, h2, hne⟩
        refine ⟨?_, h2⟩
        exact lt_of_le_of_ne h1 (fun he => hne (pos_injective a he).symm)
    by_cases hd5 : 5 ≤ pos a b
    · exact lemma5_7_interior_d5 hmax hconn hdisj hnext hnextj hi hja hji
        halpha B0 hx hd5 Bi B (Or.inl rfl)
    · have hb4 : pos a b = 4 := by omega
      exact lemma5_7_interior4_core hmax hconn hdisj hnext hnextj hi hja hji
        halpha B0 hx hb4 Bi B F (Or.inl ⟨rfl, rfl⟩)
        hFpath hFC hFnotH hFtail hi
  · subst y
    let F : G.Walk (cyc i) (cyc jn) := (cycSegWalk hc jn i).reverse
    have hFpath : F.IsPath := (cycSegWalk_isPath hc jn i).reverse
    have hFC : ∀ u ∈ F.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_reverse_tail_mem_Cmem hc jn i hu
    have hFnotH : ∀ u ∈ F.support, u ∉ H := by
      intro u hu
      apply cycSegWalk_support_not_mem_H hc hdisj jn i u
      simpa [F] using hu
    have hFtail : ∀ t : Fin L, cyc t ∈ F.support.tail ↔
        pos a jn ≤ pos a t ∧ pos a t ≤ pos a i ∧ t ≠ i := by
      intro t
      rw [show cyc t ∈ F.support.tail ↔
          pos a jn ≤ pos a t ∧ pos a t < pos a i from
        mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hpjn_le_pi]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, le_of_lt h2, fun ht => by
          rw [ht] at h2
          exact lt_irrefl _ h2⟩
      · rintro ⟨h1, h2, hne⟩
        refine ⟨h1, ?_⟩
        exact lt_of_le_of_ne h2 (fun he => hne (pos_injective a he))
    by_cases hd5 : 5 ≤ pos a b
    · exact lemma5_7_interior_d5 hmax hconn hdisj hnext hnextj hi hja hji
        halpha B0 hx hd5 Bi B (Or.inr rfl)
    · have hb4 : pos a b = 4 := by omega
      exact lemma5_7_interior4_core hmax hconn hdisj hnext hnextj hi hja hji
        halpha B0 hx hb4 Bi B F (Or.inr ⟨rfl, rfl⟩)
        hFpath hFC hFnotH hFtail hnextj.att_b

/-- **Bigalke–Jung Lemma 5(7)**: in the case `2 ≤ j < i` there is no arc
from the closed segment `C[u_1,w_1]` to `{v_{j+1}, v_i}`. -/
lemma lemma5_7 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn i x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hj : AttIdx G cyc H j) (hi : AttIdx G cyc H i)
    (hja : j ≠ a) (hji : pos a j < pos a i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (Bi : Arc G cyc H (cyc (cSucc i)) (cyc (cPred jn)))
    (B : Arc G cyc H (cyc x) (cyc y))
    (hx : InClosedSeg a b x) (hy : y = jn ∨ y = i) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hpb2 : 2 ≤ pos a b := by
    simpa [pos] using hnext.fdist_ge_two hmax hconn hdisj
  by_cases hpx1 : pos a x = 1
  · have hxu1 : x = cSucc a := by
      apply pos_injective a
      rw [hpx1, pos_cSucc_self hL a]
    have B' : Arc G cyc H (cyc (cSucc a)) (cyc y) := by
      simpa [hxu1] using B
    exact lemma5_7_xu1 hmax hconn hdisj hnext hnextj hi hja hji halpha B0 Bi
      B' hy
  · by_cases hpxw1 : pos a x = pos a b - 1
    · have hxw1 : x = cPred b := by
        apply pos_injective a
        rw [hpxw1]
        exact (pos_cPred_of_ne (base := a) (a := b) hnext.ne).symm
      have B' : Arc G cyc H (cyc (cPred b)) (cyc y) := by
        simpa [hxw1] using B
      exact lemma5_7_xw1 hmax hconn hdisj hnext hnextj hi hja hji Bi B' hy
    · have hpx_lo1 : 1 < pos a x := by
        have := hx.1
        omega
      have hpx_lt : pos a x < pos a b - 1 := by
        have := hx.2
        omega
      have hxInner : InInner a b x := by
        have hpb4 : 4 ≤ pos a b := by omega
        refine ⟨?_, ?_, ?_⟩
        · simpa [pos] using hpb4
        · have hpx2 : 2 ≤ pos a x := by omega
          simpa [pos] using hpx2
        · have hle : pos a x ≤ pos a b - 2 := by omega
          have h1 : fdist a x = pos a x := rfl
          have h2 : fdist a b = pos a b := rfl
          omega
      exact lemma5_7_interior hmax hconn hdisj hnext hnextj hi hja hji
        halpha B0 hxInner Bi B hy

lemma pos_cPred_self {L : ℕ} (hL : 3 ≤ L) (a : Fin L) : pos a (cPred a) = L - 1 := by
  have hw_ne : cPred a ≠ a := by
    intro hEq
    have h := congrArg cSucc hEq
    rw [cSucc_cPred] at h
    exact cSucc_ne_self hL a h.symm
  have hpos_lt : pos a (cPred a) < L := pos_lt a (cPred a)
  have hpos_ne0 : pos a (cPred a) ≠ 0 := by
    intro h0
    have hfd : fdist a (cPred a) = 0 := h0
    exact hw_ne (fdist_eq_zero_iff.mp hfd).symm
  by_contra hne
  have hlt : pos a (cPred a) + 1 < L := by omega
  have hs := pos_cSucc_of_lt hL hlt
  have hcs : cSucc (cPred a) = a := cSucc_cPred a
  rw [hcs, pos_self] at hs
  omega

/-- Clause (8), case `x = w_1`. -/
lemma lemma5_8_xw1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hja : j ≠ a)
    (Bj : Arc G cyc H (cyc (cSucc a)) (cyc (cPred jn)))
    (B : Arc G cyc H (cyc (cPred b)) (cyc y))
    (hy : y = jn ∨ y = a) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd2 : 2 ≤ pos a b := by
    simpa [pos] using hnext.fdist_ge_two hmax hconn hdisj
  have hpb_pos : 0 < pos a b := by omega
  have hbn_le : pos a b ≤ L - 2 := by
    simpa [pos] using next_fdist_le_sub_two hmax hconn hdisj hnext
  have hb_lt_L : pos a b < L := pos_lt a b
  have hu1_pos : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hjn_ne_b : jn ≠ b := IsNextAtt.att_b_ne_of_ne_att_a hnext hnextj hja
  have hjn_le_b : jn ≠ a → pos a b ≤ pos a jn := by
    intro hjna
    have := hnext.min hnextj.att_b hjna
    simpa [pos] using this
  have hjna_bound : jn ≠ a → pos a jn ≤ L - 2 := by
    intro hjna
    exact att_pos_le_sub_two hmax hconn hdisj hnext.att_a hnextj.att_b hjna
  have hjna_pj : jn ≠ a → pos a (cPred jn) = pos a jn - 1 := by
    intro hjna
    exact pos_cPred_of_ne (base := a) (a := jn) (Ne.symm hjna)
  have hjn_a_pj : jn = a → pos a (cPred jn) = L - 1 := by
    intro hjna
    rw [hjna]
    exact pos_cPred_self hL a
  have hwj_ge_b : pos a b ≤ pos a (cPred jn) := by
    by_cases hjna : jn = a
    · rw [hjn_a_pj hjna]
      omega
    · rw [hjna_pj hjna]
      have hle := hjn_le_b hjna
      have hne : pos a jn ≠ pos a b := fun h => hjn_ne_b.symm (pos_injective a h.symm)
      omega
  have hjna_pos : jn ≠ a → 0 < pos a jn := by
    intro hjna
    have hle := hjn_le_b hjna
    omega
  have haC : Cmem cyc (cyc a) := ⟨a, rfl⟩
  have hbC : Cmem cyc (cyc b) := ⟨b, rfl⟩
  have hw1C : Cmem cyc (cyc (cPred b)) := ⟨cPred b, rfl⟩
  have hwjC : Cmem cyc (cyc (cPred jn)) := ⟨cPred jn, rfl⟩
  have hu1C : Cmem cyc (cyc (cSucc a)) := ⟨cSucc a, rfl⟩
  have huiwj : cyc (cSucc a) ≠ cyc (cPred jn) := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hu1_pos] at hp
    have := hwj_ge_b
    omega
  have ha_w1 : cyc a ≠ cyc (cPred b) := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [pos_self, hw1_pos] at hp
    omega
  have hw1_jn : cyc (cPred b) ≠ cyc jn := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hw1_pos] at hp
    by_cases hjna : jn = a
    · rw [hjna, pos_self] at hp
      omega
    · have hle := hjn_le_b hjna
      omega
  have hbw1 : pos a (cSucc a) ≤ pos a (cPred b) := by
    rw [hu1_pos, hw1_pos]
    omega
  have hW3inf : ∀ t : Fin L,
      cyc t ∈ (cycSegWalk hc (cSucc a) (cPred b)).support.tail ↔
        1 < pos a t ∧ pos a t ≤ pos a (cPred b) := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_le hc (base := a) hbw1
      (u := cSucc a) (v := cPred b) (t := t)
    rw [hu1_pos] at h
    exact h
  rcases hy with hy | hy
  · subst y
    let W1 : G.Walk (cyc b) (cyc (cPred jn)) := cycSegWalk hc b (cPred jn)
    let W2 : G.Walk (cyc (cPred jn)) (cyc (cSucc a)) := Bj.symm.p
    let W3 : G.Walk (cyc (cSucc a)) (cyc (cPred b)) :=
      cycSegWalk hc (cSucc a) (cPred b)
    let W4 : G.Walk (cyc (cPred b)) (cyc jn) := B.p
    let W5 : G.Walk (cyc jn) (cyc a) := cycSegWalk hc jn a
    have hW1p : W1.IsPath := cycSegWalk_isPath hc b (cPred jn)
    have hW2p : W2.IsPath := Bj.symm.isPath
    have hW3p : W3.IsPath := cycSegWalk_isPath hc (cSucc a) (cPred b)
    have hW4p : W4.IsPath := B.isPath
    have hW5p : W5.IsPath := cycSegWalk_isPath hc jn a
    have hW1inf : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
        pos a b < pos a t ∧ pos a t ≤ pos a (cPred jn) := by
      intro t
      exact mem_cycSegWalk_tail_pos_of_le hc (base := a) hwj_ge_b
    have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_tail_mem_Cmem hc b (cPred jn) hu
    have hW3C : ∀ u ∈ W3.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_tail_mem_Cmem hc (cSucc a) (cPred b) hu
    have hW5C : ∀ u ∈ W5.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_tail_mem_Cmem hc jn a hu
    have hW5empty : jn = a → W5.support.tail = [] := by
      intro hjna
      subst jn
      have hnil : W5 = Walk.nil := by
        rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
        simpa [W5] using cycSegWalk_self hc a
      simp [hnil]
    have hW5tail : ∀ t : Fin L, cyc t ∈ W5.support.tail ↔
        jn ≠ a ∧ (pos a jn < pos a t ∨ pos a t ≤ 0) := by
      intro t
      by_cases hjna : jn = a
      · rw [hW5empty hjna]
        constructor
        · intro h
          exact absurd h (by simp)
        · rintro ⟨hne, -⟩
          exact absurd hjna hne
      · have hpos0 : pos a a < pos a jn := by
          rw [pos_self]
          exact hjna_pos hjna
        have h := mem_cycSegWalk_tail_pos_of_gt hc (base := a)
          (u := jn) (v := a) (t := t) hpos0
        have hpa : pos a a = 0 := pos_self a
        rw [hpa] at h
        constructor
        · intro hm
          exact ⟨hjna, h.mp hm⟩
        · rintro ⟨-, hh⟩
          exact h.mpr hh
    have hmem2 : cyc (cSucc a) ∈ W2.support.tail :=
      arc_end_mem_tail Bj.symm (fun h => huiwj h.symm)
    have hmem4 : cyc jn ∈ W4.support.tail :=
      arc_end_mem_tail B hw1_jn
    have D12 : W1.support.tail.Disjoint W2.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C Bj.symm hu1C hW1C ?_
      intro hm
      have hp := (hW1inf (cSucc a)).mp hm
      rw [hu1_pos] at hp
      omega
    have D13 : W1.support.tail.Disjoint W3.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW3C ?_
      intro t h1 h3
      have p1 := (hW1inf t).mp h1
      have p3 := (hW3inf t).mp h3
      rw [hw1_pos] at p3
      omega
    have D14 : W1.support.tail.Disjoint W4.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C B ⟨jn, rfl⟩ hW1C ?_
      intro hm
      have hp := (hW1inf jn).mp hm
      by_cases hjna : jn = a
      · rw [hjna, pos_self] at hp
        omega
      · rw [hjna_pj hjna] at hp
        omega
    have D15 : W1.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW5C ?_
      intro t h1 h5
      have p1 := (hW1inf t).mp h1
      have p5 := (hW5tail t).mp h5
      have hpj := hjna_pj p5.1
      omega
    have D23 : W2.support.tail.Disjoint W3.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bj.symm hu1C hW3C ?_
      apply start_not_mem_tail hW3p
    have D24 : W2.support.tail.Disjoint W4.support.tail := by
      refine arc_tail_disjoint_of_no_share_interior Bj.symm B hu1C ⟨jn, rfl⟩ ?_ ?_
      · intro hEq
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hu1_pos] at hp
        by_cases hjna : jn = a
        · rw [hjna, pos_self] at hp
          omega
        · have hle := hjn_le_b hjna
          omega
      · intro z hz2 hz2wj hz2ui hz4 hz4x hz4y
        have hC : Arc G cyc H (cyc (cPred jn)) (cyc (cPred b)) :=
          arc_between_starts_of_share_interior Bj.symm B hz2 hz2wj hz2ui
            hz4 hz4x hz4y
        exact no_arc_WPred_distinct hmax hconn hdisj hjn_ne_b
          hnextj.att_b hnext.att_b hC
    have D25 : W2.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bj.symm hu1C hW5C ?_
      intro hm
      by_cases hjna : jn = a
      · rw [hW5empty hjna] at hm
        simp at hm
      · have h5 := (hW5tail (cSucc a)).mp hm
        rw [hu1_pos] at h5
        have hle := hjn_le_b h5.1
        omega
    have D34 : W3.support.tail.Disjoint W4.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C B ⟨jn, rfl⟩ hW3C ?_
      intro hm
      have p3 := (hW3inf jn).mp hm
      rw [hw1_pos] at p3
      by_cases hjna : jn = a
      · rw [hjna, pos_self] at p3
        omega
      · have hle := hjn_le_b hjna
        omega
    have D35 : W3.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW3C hW5C ?_
      intro t h3 h5
      have p3 := (hW3inf t).mp h3
      have p5 := (hW5tail t).mp h5
      have hle := hjn_le_b p5.1
      rw [hw1_pos] at p3
      omega
    have D45 : W4.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C B ⟨jn, rfl⟩ hW5C ?_
      exact start_not_mem_tail hW5p
    let C : Chain V G (cyc b) (cyc a) :=
      Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
        (Chain.cons W5 (Chain.nil (G := G) (cyc a))))))
    have hAll : C.AllPath :=
      ⟨hW1p, hW2p, hW3p, hW4p, hW5p, trivial⟩
    have hPair : C.PairTail :=
      chain5_pairTail W1 W2 W3 W4 W5
        D12 D13 D14 D15 D23 D24 D25 D34 D35 D45
    have hsnot : cyc b ∉ C.tails.flatten := by
      intro hm
      rw [mem_tails5_iff] at hm
      rcases hm with h1 | hrest
      · have hp := (hW1inf b).mp h1
        omega
      rcases hrest with h2 | hrest
      · have hEq := arc_reverse_Cmem_of_mem_tail Bj hu1C h2 ⟨b, rfl⟩
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hu1_pos] at hp
        omega
      rcases hrest with h3 | hrest
      · have hp := (hW3inf b).mp h3
        rw [hw1_pos] at hp
        omega
      rcases hrest with h4 | h5
      · have hEq := arc_Cmem_of_mem_tail B ⟨jn, rfl⟩ h4 ⟨b, rfl⟩
        exact hjn_ne_b (hcyc hEq).symm
      · have h5' := (hW5tail b).mp h5
        have hle := hjn_le_b h5'.1
        omega
    have hcover : ∀ t : Fin L, cyc t = cyc b ∨ cyc t ∈ C.tails.flatten := by
      intro t
      by_cases htb : t = b
      · left; rw [htb]
      · right
        rw [mem_tails5_iff]
        by_cases htj : t = jn
        · rw [htj]
          exact Or.inr (Or.inr (Or.inr (Or.inl hmem4)))
        by_cases htu : t = cSucc a
        · rw [htu]
          exact Or.inr (Or.inl hmem2)
        have hpt_ne_b : pos a t ≠ pos a b := by
          intro hp
          exact htb (pos_injective a hp)
        have hpt_ne_u1 : pos a t ≠ 1 := by
          intro hp
          exact htu (pos_injective a (by rw [hp, hu1_pos]))
        by_cases hpt0 : pos a t = 0
        · have hta : t = a := pos_injective a (by rw [hpt0, pos_self])
          by_cases hjna : jn = a
          · exact absurd (hta.trans hjna.symm) htj
          · rw [hta]
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ((hW5tail a).mpr ⟨hjna, Or.inr (by rw [pos_self])⟩))))
        · have hpt_ge1 : 1 ≤ pos a t := Nat.one_le_iff_ne_zero.mpr hpt0
          have hpt_gt1 : 1 < pos a t :=
            lt_of_le_of_ne hpt_ge1 (Ne.symm hpt_ne_u1)
          by_cases hlow : pos a t < pos a b
          · refine Or.inr (Or.inr (Or.inl ?_))
            exact (hW3inf t).mpr ⟨hpt_gt1, by rw [hw1_pos]; omega⟩
          · have hge_b : pos a b ≤ pos a t := le_of_not_gt hlow
            have hgt_b : pos a b < pos a t :=
              lt_of_le_of_ne hge_b (Ne.symm hpt_ne_b)
            by_cases hjna : jn = a
            · refine Or.inl ((hW1inf t).mpr ⟨hgt_b, ?_⟩)
              rw [hjn_a_pj hjna]
              have hltL : pos a t < L := pos_lt a t
              omega
            · by_cases hltjn : pos a t < pos a jn
              · refine Or.inl ((hW1inf t).mpr ⟨hgt_b, ?_⟩)
                rw [hjna_pj hjna]
                omega
              · have hge_jn : pos a jn ≤ pos a t := le_of_not_gt hltjn
                have hne_jn : pos a jn ≠ pos a t := by
                  intro hp
                  exact htj (pos_injective a hp).symm
                have hgt_jn : pos a jn < pos a t :=
                  lt_of_le_of_ne hge_jn hne_jn
                exact Or.inr (Or.inr (Or.inr (Or.inr
                  ((hW5tail t).mpr ⟨hjna, Or.inl hgt_jn⟩))))
    have hnoH : ∀ u, u = cyc b ∨ u ∈ C.tails.flatten → u ∉ H := by
      intro u hu huH
      rcases hu with hu | hu
      · rw [hu] at huH
        exact hdisj (cyc b) huH b rfl
      · rw [mem_tails5_iff] at hu
        rcases hu with h1 | hrest
        · exact cycSegWalk_support_not_mem_H hc hdisj b (cPred jn) u
            (List.mem_of_mem_tail h1) huH
        rcases hrest with h2 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints Bj.symm
            ⟨cPred jn, rfl⟩ ⟨cSucc a, rfl⟩ hdisj u
            (List.mem_of_mem_tail h2) huH
        rcases hrest with h3 | hrest
        · apply cycSegWalk_support_not_mem_H hc hdisj (cSucc a) (cPred b) u
          · simpa [W3] using List.mem_of_mem_tail h3
          · exact huH
        rcases hrest with h4 | h5
        · exact arc_support_not_mem_H_of_cycle_endpoints B
            ⟨cPred b, rfl⟩ ⟨jn, rfl⟩ hdisj u
            (List.mem_of_mem_tail h4) huH
        · apply cycSegWalk_support_not_mem_H hc hdisj jn a u
          · simpa [W5] using List.mem_of_mem_tail h5
          · exact huH
    exact false_of_spanning_chain hmax hconn hdisj hnext.att_b hnext.att_a hnext.ne.symm C
      hAll hPair hsnot hcover hnoH
  · subst y
    let W1 : G.Walk (cyc jn) (cyc a) := cycSegWalk hc jn a
    let W2 : G.Walk (cyc a) (cyc (cPred b)) := B.symm.p
    let W3 : G.Walk (cyc (cPred b)) (cyc (cSucc a)) :=
      (cycSegWalk hc (cSucc a) (cPred b)).reverse
    let W4 : G.Walk (cyc (cSucc a)) (cyc (cPred jn)) := Bj.p
    let W5 : G.Walk (cyc (cPred jn)) (cyc b) :=
      (cycSegWalk hc b (cPred jn)).reverse
    have hW1p : W1.IsPath := cycSegWalk_isPath hc jn a
    have hW2p : W2.IsPath := B.symm.isPath
    have hW3p : W3.IsPath := (cycSegWalk_isPath hc (cSucc a) (cPred b)).reverse
    have hW4p : W4.IsPath := Bj.isPath
    have hW5p : W5.IsPath := (cycSegWalk_isPath hc b (cPred jn)).reverse
    have hW3inf : ∀ t : Fin L, cyc t ∈ W3.support.tail ↔
        pos a (cSucc a) ≤ pos a t ∧ pos a t < pos a (cPred b) := by
      intro t
      exact mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hbw1
    have hW5inf : ∀ t : Fin L, cyc t ∈ W5.support.tail ↔
        pos a b ≤ pos a t ∧ pos a t < pos a (cPred jn) := by
      intro t
      exact mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hwj_ge_b
    have hW1empty : jn = a → W1.support.tail = [] := by
      intro hjna
      subst jn
      have hnil : W1 = Walk.nil := by
        rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
        simpa [W1] using cycSegWalk_self hc a
      simp [hnil]
    have hW1tail : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
        jn ≠ a ∧ (pos a jn < pos a t ∨ pos a t ≤ 0) := by
      intro t
      by_cases hjna : jn = a
      · rw [hW1empty hjna]
        constructor
        · intro h
          exact absurd h (by simp)
        · rintro ⟨hne, -⟩
          exact absurd hjna hne
      · have hpos0 : pos a a < pos a jn := by
          rw [pos_self]
          exact hjna_pos hjna
        have h := mem_cycSegWalk_tail_pos_of_gt hc (base := a)
          (u := jn) (v := a) (t := t) hpos0
        have hpa : pos a a = 0 := pos_self a
        rw [hpa] at h
        constructor
        · intro hm
          exact ⟨hjna, h.mp hm⟩
        · rintro ⟨-, hh⟩
          exact h.mpr hh
    have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_tail_mem_Cmem hc jn a hu
    have hW3C : ∀ u ∈ W3.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_reverse_tail_mem_Cmem hc (cSucc a) (cPred b) hu
    have hW5C : ∀ u ∈ W5.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_reverse_tail_mem_Cmem hc b (cPred jn) hu
    have hne_w1_wj : cyc (cPred b) ≠ cyc (cPred jn) := by
      intro hEq
      have h := cPred_injective' (hcyc hEq)
      exact hjn_ne_b h.symm
    have hmem2 : cyc (cPred b) ∈ W2.support.tail :=
      arc_reverse_start_mem_tail B ha_w1.symm
    have hmem4 : cyc (cPred jn) ∈ W4.support.tail :=
      arc_end_mem_tail Bj huiwj
    have D12 : W1.support.tail.Disjoint W2.support.tail := by
      by_cases hjna : jn = a
      · rw [hW1empty hjna]
        exact List.disjoint_nil_left _
      · apply list_disjoint_symm
        refine arc_tail_disjoint_of_tail_C B.symm hw1C hW1C ?_
        intro hm
        have h1 := (hW1tail (cPred b)).mp hm
        have hge := hwj_ge_b
        rw [hw1_pos] at h1
        have hle := hjn_le_b h1.1
        omega
    have D13 : W1.support.tail.Disjoint W3.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW3C ?_
      intro t h1 h3
      by_cases hjna : jn = a
      · rw [hW1empty hjna] at h1
        simp at h1
      · have p1 := (hW1tail t).mp h1
        have p3 := (hW3inf t).mp h3
        rw [hu1_pos, hw1_pos] at p3
        have hle := hjn_le_b p1.1
        omega
    have D14 : W1.support.tail.Disjoint W4.support.tail := by
      by_cases hjna : jn = a
      · rw [hW1empty hjna]
        exact List.disjoint_nil_left _
      · apply list_disjoint_symm
        refine arc_tail_disjoint_of_tail_C Bj hwjC hW1C ?_
        intro hm
        have h1 := (hW1tail (cPred jn)).mp hm
        have hposj := hjna_pos h1.1
        rw [hjna_pj h1.1] at h1
        omega
    have D15 : W1.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW5C ?_
      intro t h1 h5
      by_cases hjna : jn = a
      · rw [hW1empty hjna] at h1
        simp at h1
      · have p1 := (hW1tail t).mp h1
        have p5 := (hW5inf t).mp h5
        rw [hjna_pj p1.1] at p5
        omega
    have D23 : W2.support.tail.Disjoint W3.support.tail := by
      refine arc_tail_disjoint_of_tail_C B.symm hw1C hW3C ?_
      intro hm
      have p3 := (hW3inf (cPred b)).mp hm
      rw [hw1_pos] at p3
      omega
    have D24 : W2.support.tail.Disjoint W4.support.tail := by
      refine arc_tail_disjoint_of_consec_starts hmax hw1C hwjC hne_w1_wj B.symm Bj
    have D25 : W2.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C B.symm hw1C hW5C ?_
      intro hm
      have p5 := (hW5inf (cPred b)).mp hm
      rw [hw1_pos] at p5
      omega
    have D34 : W3.support.tail.Disjoint W4.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C Bj hwjC hW3C ?_
      intro hm
      have p3 := (hW3inf (cPred jn)).mp hm
      rw [hu1_pos, hw1_pos] at p3
      have hge := hwj_ge_b
      omega
    have D35 : W3.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW3C hW5C ?_
      intro t h3 h5
      have p3 := (hW3inf t).mp h3
      have p5 := (hW5inf t).mp h5
      rw [hu1_pos, hw1_pos] at p3
      omega
    have D45 : W4.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bj hwjC hW5C ?_
      intro hm
      have p5 := (hW5inf (cPred jn)).mp hm
      omega
    let C : Chain V G (cyc jn) (cyc b) :=
      Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
        (Chain.cons W5 (Chain.nil (G := G) (cyc b))))))
    have hAll : C.AllPath :=
      ⟨hW1p, hW2p, hW3p, hW4p, hW5p, trivial⟩
    have hPair : C.PairTail :=
      chain5_pairTail W1 W2 W3 W4 W5
        D12 D13 D14 D15 D23 D24 D25 D34 D35 D45
    have hsnot : cyc jn ∉ C.tails.flatten := by
      intro hm
      rw [mem_tails5_iff] at hm
      rcases hm with h1 | hrest
      · by_cases hjna : jn = a
        · rw [hW1empty hjna] at h1
          simp at h1
        · have p1 := (hW1tail jn).mp h1
          have hle := hjn_le_b p1.1
          omega
      rcases hrest with h2 | hrest
      · have hEq := arc_reverse_Cmem_of_mem_tail B hw1C h2 ⟨jn, rfl⟩
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hw1_pos] at hp
        by_cases hjna : jn = a
        · rw [hjna, pos_self] at hp
          omega
        · have hle := hjn_le_b hjna
          omega
      rcases hrest with h3 | hrest
      · have p3 := (hW3inf jn).mp h3
        rw [hu1_pos, hw1_pos] at p3
        by_cases hjna : jn = a
        · rw [hjna, pos_self] at p3
          omega
        · have hle := hjn_le_b hjna
          omega
      rcases hrest with h4 | h5
      · have hEq := arc_Cmem_of_mem_tail Bj hwjC h4 ⟨jn, rfl⟩
        have hp := congrArg (pos a) (hcyc hEq)
        by_cases hjna : jn = a
        · rw [hjna, pos_self, pos_cPred_self hL a] at hp
          omega
        · rw [hjna_pj hjna] at hp
          omega
      · have p5 := (hW5inf jn).mp h5
        by_cases hjna : jn = a
        · have hle := p5.1
          rw [hjna, pos_self] at hle
          omega
        · rw [hjna_pj hjna] at p5
          omega
    have hcover : ∀ t : Fin L, cyc t = cyc jn ∨ cyc t ∈ C.tails.flatten := by
      intro t
      by_cases htj : t = jn
      · left; rw [htj]
      · right
        rw [mem_tails5_iff]
        by_cases htw1 : t = cPred b
        · rw [htw1]
          exact Or.inr (Or.inl hmem2)
        by_cases htwj : t = cPred jn
        · rw [htwj]
          exact Or.inr (Or.inr (Or.inr (Or.inl hmem4)))
        have hpt_ne_jn : pos a t ≠ pos a jn := by
          intro hp
          exact htj (pos_injective a hp)
        have hpt_ne_w1 : pos a t ≠ pos a (cPred b) := by
          intro hp
          exact htw1 (pos_injective a hp)
        have hpt_ne_wj : pos a t ≠ pos a (cPred jn) := by
          intro hp
          exact htwj (pos_injective a hp)
        by_cases hjna : jn = a
        · have hpt_ne0 : pos a t ≠ 0 := by
            intro hp
            exact htj (pos_injective a (by rw [hp, hjna, pos_self]))
          have hpt_ge1 : 1 ≤ pos a t := Nat.one_le_iff_ne_zero.mpr hpt_ne0
          have hw1_eq : pos a (cPred b) = pos a b - 1 := hw1_pos
          by_cases hltw1 : pos a t < pos a (cPred b)
          · refine Or.inr (Or.inr (Or.inl ?_))
            exact (hW3inf t).mpr ⟨by rw [hu1_pos]; omega, hltw1⟩
          · have hgtw1 : pos a (cPred b) < pos a t :=
              lt_of_le_of_ne (le_of_not_gt hltw1) (Ne.symm hpt_ne_w1)
            have hwjL : pos a (cPred jn) = L - 1 := hjn_a_pj hjna
            have hltL : pos a t < L := pos_lt a t
            have hltwj : pos a t < pos a (cPred jn) := by
              rw [hwjL]
              have hneL : pos a t ≠ L - 1 := by
                intro hp
                exact hpt_ne_wj (by rw [hwjL, hp])
              omega
            refine Or.inr (Or.inr (Or.inr (Or.inr ((hW5inf t).mpr ⟨?_, hltwj⟩))))
            rw [hw1_pos] at hgtw1
            omega
        · have hge_b : pos a b ≤ pos a (cPred jn) := hwj_ge_b
          by_cases hpt0 : pos a t = 0
          · have hta : t = a := pos_injective a (by rw [hpt0, pos_self])
            rw [hta]
            exact Or.inl ((hW1tail a).mpr ⟨hjna, Or.inr (by rw [pos_self])⟩)
          · have hpt_ge1 : 1 ≤ pos a t := Nat.one_le_iff_ne_zero.mpr hpt0
            by_cases hltw1 : pos a t < pos a (cPred b)
            · refine Or.inr (Or.inr (Or.inl ?_))
              exact (hW3inf t).mpr ⟨by rw [hu1_pos]; omega, hltw1⟩
            · have hgtw1 : pos a (cPred b) < pos a t :=
                lt_of_le_of_ne (le_of_not_gt hltw1) (Ne.symm hpt_ne_w1)
              rw [hw1_pos] at hgtw1
              by_cases hltwj : pos a t < pos a (cPred jn)
              · refine Or.inr (Or.inr (Or.inr (Or.inr ((hW5inf t).mpr ⟨?_, hltwj⟩))))
                omega
              · have hgtwj : pos a (cPred jn) < pos a t :=
                  lt_of_le_of_ne (le_of_not_gt hltwj) (Ne.symm hpt_ne_wj)
                rw [hjna_pj hjna] at hgtwj
                have hge_jn : pos a jn ≤ pos a t := by omega
                have hgtjn : pos a jn < pos a t :=
                  lt_of_le_of_ne hge_jn (Ne.symm hpt_ne_jn)
                exact Or.inl ((hW1tail t).mpr ⟨hjna, Or.inl hgtjn⟩)
    have hnoH : ∀ u, u = cyc jn ∨ u ∈ C.tails.flatten → u ∉ H := by
      intro u hu huH
      rcases hu with hu | hu
      · rw [hu] at huH
        exact hdisj (cyc jn) huH jn rfl
      · rw [mem_tails5_iff] at hu
        rcases hu with h1 | hrest
        · apply cycSegWalk_support_not_mem_H hc hdisj jn a u
          · simpa [W1] using List.mem_of_mem_tail h1
          · exact huH
        rcases hrest with h2 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints B.symm
            ⟨a, rfl⟩ ⟨cPred b, rfl⟩ hdisj u
            (List.mem_of_mem_tail h2) huH
        rcases hrest with h3 | hrest
        · apply cycSegWalk_support_not_mem_H hc hdisj (cSucc a) (cPred b) u
          · simpa [W3] using List.mem_of_mem_tail h3
          · exact huH
        rcases hrest with h4 | h5
        · exact arc_support_not_mem_H_of_cycle_endpoints Bj
            ⟨cSucc a, rfl⟩ ⟨cPred jn, rfl⟩ hdisj u
            (List.mem_of_mem_tail h4) huH
        · apply cycSegWalk_support_not_mem_H hc hdisj b (cPred jn) u
          · simpa [W5] using List.mem_of_mem_tail h5
          · exact huH
    exact false_of_spanning_chain hmax hconn hdisj hnextj.att_b hnext.att_b hjn_ne_b C
      hAll hPair hsnot hcover hnoH

set_option maxHeartbeats 1000000 in
/-- Clause (8), interior case with `d = pos a b ≥ 5`, using the full `L_1` shell. -/
lemma lemma5_8_interior_d5 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hja : j ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (Bj : Arc G cyc H (cyc (cSucc a)) (cyc (cPred jn)))
    (hx : InInner a b x)
    (B : Arc G cyc H (cyc x) (cyc y))
    (hy : y = jn ∨ y = a)
    (hd5 : 5 ≤ pos a b) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd4 : 4 ≤ pos a b := hx.1
  have hpx2 : 2 ≤ pos a x := hx.2.1
  have hpx3 : pos a x + 2 ≤ pos a b := hx.2.2
  have hd2 : 2 ≤ pos a b := by omega
  have hpb_pos : 0 < pos a b := by omega
  have hb_lt_L : pos a b < L := pos_lt a b
  have hu1_pos : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hjn_ne_b : jn ≠ b := IsNextAtt.att_b_ne_of_ne_att_a hnext hnextj hja
  have hjn_le_b : jn ≠ a → pos a b ≤ pos a jn := by
    intro hjna
    have := hnext.min hnextj.att_b hjna
    simpa [pos] using this
  have hjna_pj : jn ≠ a → pos a (cPred jn) = pos a jn - 1 := by
    intro hjna
    exact pos_cPred_of_ne (base := a) (a := jn) (Ne.symm hjna)
  have hjn_a_pj : jn = a → pos a (cPred jn) = L - 1 := by
    intro hjna
    rw [hjna]
    exact pos_cPred_self hL a
  have hwj_ge_b : pos a b ≤ pos a (cPred jn) := by
    by_cases hjna : jn = a
    · rw [hjn_a_pj hjna]
      omega
    · rw [hjna_pj hjna]
      have hle := hjn_le_b hjna
      have hne : pos a jn ≠ pos a b := fun h => hjn_ne_b.symm (pos_injective a h.symm)
      omega
  have hjna_pos : jn ≠ a → 0 < pos a jn := by
    intro hjna
    have hle := hjn_le_b hjna
    omega
  have hxC : Cmem cyc (cyc x) := ⟨x, rfl⟩
  have hw1C : Cmem cyc (cyc (cPred b)) := ⟨cPred b, rfl⟩
  have hwjC : Cmem cyc (cyc (cPred jn)) := ⟨cPred jn, rfl⟩
  have hu1C : Cmem cyc (cyc (cSucc a)) := ⟨cSucc a, rfl⟩
  have huiwj : cyc (cSucc a) ≠ cyc (cPred jn) := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hu1_pos] at hp
    have := hwj_ge_b
    omega
  have hne_w1_wj : cyc (cPred b) ≠ cyc (cPred jn) := by
    intro hEq
    have h := cPred_injective' (hcyc hEq)
    exact hjn_ne_b h.symm
  have hwj_ne_w1 : cyc (cPred jn) ≠ cyc (cPred b) := hne_w1_wj.symm
  have hui_x : cyc (cSucc a) ≠ cyc x := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hu1_pos] at hp
    have hpx := hpx2
    omega
  have hw1_x : cyc (cPred b) ≠ cyc x := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hw1_pos] at hp
    have hpx := hpx3
    omega
  have hx_wj : cyc x ≠ cyc (cPred jn) := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    have hpx_le : pos a x + 2 ≤ pos a b := hpx3
    by_cases hjna : jn = a
    · rw [hjn_a_pj hjna] at hp
      omega
    · rw [hjna_pj hjna] at hp
      have hle := hjn_le_b hjna
      omega
  have hx_jn : cyc x ≠ cyc jn := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    have hpx := hpx3
    by_cases hjna : jn = a
    · rw [hjna, pos_self] at hp
      omega
    · have hle := hjn_le_b hjna
      omega
  have hbw1 : pos a (cSucc a) ≤ pos a (cPred b) := by
    rw [hu1_pos, hw1_pos]
    omega
  have hW3inf : ∀ t : Fin L, cyc t ∈ (cycSegWalk hc (cSucc a) (cPred b)).support.tail ↔
      1 < pos a t ∧ pos a t ≤ pos a (cPred b) := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_le hc (base := a) hbw1
      (u := cSucc a) (v := cPred b) (t := t)
    rw [hu1_pos] at h
    exact h
  obtain ⟨W, hWp, hWC, hWnoH, hWmem⟩ :=
    exists_shell_u1_others_w1_to_x hmax hconn hdisj hnext halpha B0 hx hd5
  have hWtail : ∀ t : Fin L, cyc t ∈ W.support.tail ↔
      (InInner a b t ∧ t ≠ x) ∨ t = cPred b ∨ t = x := by
    intro t
    rw [mem_tail_iff_of_isPath hWp, hWmem t]
    constructor
    · rintro ⟨h, hne⟩
      rcases h with h | h | h | h
      · exact absurd (congrArg cyc h) hne
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (⟨hin, hne⟩ | hw | hxeq)
      · refine ⟨Or.inr (Or.inl ⟨hin, hne⟩), ?_⟩
        intro hEq
        have ht : t = cSucc a := hcyc hEq
        have hp : 2 ≤ pos a t := hin.2.1
        rw [ht, hu1_pos] at hp
        omega
      · refine ⟨Or.inr (Or.inr (Or.inl hw)), ?_⟩
        intro hEq
        have ht : t = cSucc a := hcyc hEq
        have hp : pos a t = 1 := by rw [ht, hu1_pos]
        rw [hw, hw1_pos] at hp
        omega
      · refine ⟨Or.inr (Or.inr (Or.inr hxeq)), ?_⟩
        intro hEq
        have ht : t = cSucc a := hcyc hEq
        have hp : pos a t = 1 := by rw [ht, hu1_pos]
        rw [hxeq] at hp
        have hpx := hpx2
        omega
  have hWtailC : ∀ u ∈ W.support.tail, Cmem cyc u :=
    fun u hu => hWC u (List.mem_of_mem_tail hu)
  have hWrevp : W.reverse.IsPath := hWp.reverse
  have hWrevtail : ∀ t : Fin L, cyc t ∈ W.reverse.support.tail ↔
      t = cSucc a ∨ (InInner a b t ∧ t ≠ x) ∨ t = cPred b := by
    intro t
    have hmemrev : cyc t ∈ W.reverse.support ↔ cyc t ∈ W.support := by
      rw [Walk.support_reverse]
      simp
    rw [mem_tail_iff_of_isPath hWrevp, hmemrev, hWmem t]
    constructor
    · rintro ⟨h, hne⟩
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd (congrArg cyc h) hne
    · rintro (h | ⟨hin, hne⟩ | hw)
      · refine ⟨Or.inl h, ?_⟩
        intro hEq
        have ht : t = x := hcyc hEq
        have hp : pos a (cSucc a) = pos a x := by rw [← h, ht]
        rw [hu1_pos] at hp
        have hpx := hpx2
        omega
      · refine ⟨Or.inr (Or.inl ⟨hin, hne⟩), ?_⟩
        intro hEq
        exact hne (hcyc hEq)
      · refine ⟨Or.inr (Or.inr (Or.inl hw)), ?_⟩
        intro hEq
        exact hw1_x (by rw [← hw]; exact hEq)
  have hWrevtailC : ∀ u ∈ W.reverse.support.tail, Cmem cyc u := by
    intro u hu
    apply hWC u
    have := List.mem_of_mem_tail hu
    simpa using this
  rcases hy with hy | hy
  · subst y
    let W1 : G.Walk (cyc b) (cyc (cPred jn)) := cycSegWalk hc b (cPred jn)
    let W2 : G.Walk (cyc (cPred jn)) (cyc (cSucc a)) := Bj.symm.p
    let W3 : G.Walk (cyc (cSucc a)) (cyc x) := W
    let W4 : G.Walk (cyc x) (cyc jn) := B.p
    let W5 : G.Walk (cyc jn) (cyc a) := cycSegWalk hc jn a
    have hW1p : W1.IsPath := cycSegWalk_isPath hc b (cPred jn)
    have hW2p : W2.IsPath := Bj.symm.isPath
    have hW3p : W3.IsPath := hWp
    have hW4p : W4.IsPath := B.isPath
    have hW5p : W5.IsPath := cycSegWalk_isPath hc jn a
    have hW1inf : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
        pos a b < pos a t ∧ pos a t ≤ pos a (cPred jn) := by
      intro t
      exact mem_cycSegWalk_tail_pos_of_le hc (base := a) hwj_ge_b
    have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_tail_mem_Cmem hc b (cPred jn) hu
    have hW3C : ∀ u ∈ W3.support.tail, Cmem cyc u := hWtailC
    have hW5C : ∀ u ∈ W5.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_tail_mem_Cmem hc jn a hu
    have hW5empty : jn = a → W5.support.tail = [] := by
      intro hjna
      subst jn
      have hnil : W5 = Walk.nil := by
        rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
        simpa [W5] using cycSegWalk_self hc a
      simp [hnil]
    have hW5tail : ∀ t : Fin L, cyc t ∈ W5.support.tail ↔
        jn ≠ a ∧ (pos a jn < pos a t ∨ pos a t ≤ 0) := by
      intro t
      by_cases hjna : jn = a
      · rw [hW5empty hjna]
        constructor
        · intro h
          exact absurd h (by simp)
        · rintro ⟨hne, -⟩
          exact absurd hjna hne
      · have hpos0 : pos a a < pos a jn := by
          rw [pos_self]
          exact hjna_pos hjna
        have h := mem_cycSegWalk_tail_pos_of_gt hc (base := a)
          (u := jn) (v := a) (t := t) hpos0
        have hpa : pos a a = 0 := pos_self a
        rw [hpa] at h
        constructor
        · intro hm
          exact ⟨hjna, h.mp hm⟩
        · rintro ⟨-, hh⟩
          exact h.mpr hh
    have hmem2 : cyc (cSucc a) ∈ W2.support.tail :=
      arc_end_mem_tail Bj.symm (fun h => huiwj h.symm)
    have hmem4 : cyc jn ∈ W4.support.tail :=
      arc_end_mem_tail B hx_jn
    have hmem3x : cyc x ∈ W3.support.tail := (hWtail x).mpr (Or.inr (Or.inr rfl))
    have D12 : W1.support.tail.Disjoint W2.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C Bj.symm hu1C hW1C ?_
      intro hm
      have hp := (hW1inf (cSucc a)).mp hm
      rw [hu1_pos] at hp
      omega
    have D13 : W1.support.tail.Disjoint W3.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW3C ?_
      intro t h1 h3
      have p1 := (hW1inf t).mp h1
      have p3 := (hWtail t).mp h3
      rcases p3 with ⟨hin, -⟩ | hw | hxeq
      · have hp2 : pos a t + 2 ≤ pos a b := hin.2.2
        omega
      · rw [hw, hw1_pos] at p1
        omega
      · rw [hxeq] at p1
        have hp2 := hpx3
        omega
    have D14 : W1.support.tail.Disjoint W4.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C B ⟨jn, rfl⟩ hW1C ?_
      intro hm
      have hp := (hW1inf jn).mp hm
      by_cases hjna : jn = a
      · rw [hjna, pos_self] at hp
        omega
      · rw [hjna_pj hjna] at hp
        omega
    have D15 : W1.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW5C ?_
      intro t h1 h5
      have p1 := (hW1inf t).mp h1
      have p5 := (hW5tail t).mp h5
      have hpj := hjna_pj p5.1
      omega
    have D23 : W2.support.tail.Disjoint W3.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bj.symm hu1C hW3C ?_
      exact start_not_mem_tail hW3p
    have D24 : W2.support.tail.Disjoint W4.support.tail := by
      refine arc_tail_disjoint_of_no_share_interior Bj.symm B hu1C ⟨jn, rfl⟩ ?_ ?_
      · intro hEq
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hu1_pos] at hp
        by_cases hjna : jn = a
        · rw [hjna, pos_self] at hp
          omega
        · have hle := hjn_le_b hjna
          omega
      · intro z hz2 hz2wj hz2ui hz4 hz4x hz4y
        have hArc : Arc G cyc H (cyc (cPred jn)) (cyc x) :=
          arc_between_starts_of_share_interior Bj.symm B hz2 hz2wj hz2ui
            hz4 hz4x hz4y
        exact no_arc_inner_to_WPred_other hmax hconn hdisj hnext halpha B0 hx
          (mem_WPred.mpr ⟨jn, hnextj.att_b, rfl⟩) hwj_ne_w1 hArc.symm
    have D25 : W2.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bj.symm hu1C hW5C ?_
      intro hm
      by_cases hjna : jn = a
      · rw [hW5empty hjna] at hm
        simp at hm
      · have h5 := (hW5tail (cSucc a)).mp hm
        rw [hu1_pos] at h5
        have hle := hjn_le_b h5.1
        omega
    have D34 : W3.support.tail.Disjoint W4.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C B ⟨jn, rfl⟩ hW3C ?_
      intro hm
      have p3 := (hWtail jn).mp hm
      rcases p3 with ⟨hin, -⟩ | hw | hxeq
      · have hp1 : 2 ≤ pos a jn := hin.2.1
        have hp : pos a jn + 2 ≤ pos a b := hin.2.2
        by_cases hjna : jn = a
        · rw [hjna, pos_self] at hp1
          omega
        · have hle := hjn_le_b hjna
          omega
      · have hp := congrArg (pos a) hw
        rw [hw1_pos] at hp
        by_cases hjna : jn = a
        · rw [hjna, pos_self] at hp
          omega
        · have hle := hjn_le_b hjna
          omega
      · have hp := congrArg (pos a) hxeq
        have hpx := hpx3
        have hpx2' := hpx2
        by_cases hjna : jn = a
        · rw [hjna, pos_self] at hp
          omega
        · have hle := hjn_le_b hjna
          omega
    have D35 : W3.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW3C hW5C ?_
      intro t h3 h5
      have p3 := (hWtail t).mp h3
      have p5 := (hW5tail t).mp h5
      rcases p3 with ⟨hin, -⟩ | hw | hxeq
      · have hle := hjn_le_b p5.1
        have hp1 : 2 ≤ pos a t := hin.2.1
        have hp2 : pos a t + 2 ≤ pos a b := hin.2.2
        have h5or := p5.2
        omega
      · have hle := hjn_le_b p5.1
        have h5or := p5.2
        rw [hw, hw1_pos] at h5or
        omega
      · have hle := hjn_le_b p5.1
        have h5or := p5.2
        rw [hxeq] at h5or
        have hp2 := hpx3
        omega
    have D45 : W4.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C B ⟨jn, rfl⟩ hW5C ?_
      exact start_not_mem_tail hW5p
    let C : Chain V G (cyc b) (cyc a) :=
      Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
        (Chain.cons W5 (Chain.nil (G := G) (cyc a))))))
    have hAll : C.AllPath :=
      ⟨hW1p, hW2p, hW3p, hW4p, hW5p, trivial⟩
    have hPair : C.PairTail :=
      chain5_pairTail W1 W2 W3 W4 W5
        D12 D13 D14 D15 D23 D24 D25 D34 D35 D45
    have hsnot : cyc b ∉ C.tails.flatten := by
      intro hm
      rw [mem_tails5_iff] at hm
      rcases hm with h1 | hrest
      · have hp := (hW1inf b).mp h1
        omega
      rcases hrest with h2 | hrest
      · have hEq := arc_Cmem_of_mem_tail Bj.symm hu1C h2 ⟨b, rfl⟩
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hu1_pos] at hp
        omega
      rcases hrest with h3 | hrest
      · have p3 := (hWtail b).mp h3
        rcases p3 with ⟨hin, -⟩ | hw | hxeq
        · have hp := hin.2.2
          omega
        · have hp := congrArg (pos a) hw
          rw [hw1_pos] at hp
          omega
        · have hp := congrArg (pos a) hxeq
          have hpx := hpx3
          omega
      rcases hrest with h4 | h5
      · have hEq := arc_Cmem_of_mem_tail B ⟨jn, rfl⟩ h4 ⟨b, rfl⟩
        exact hjn_ne_b (hcyc hEq).symm
      · have h5' := (hW5tail b).mp h5
        have hle := hjn_le_b h5'.1
        omega
    have hcover : ∀ t : Fin L, cyc t = cyc b ∨ cyc t ∈ C.tails.flatten := by
      intro t
      by_cases htb : t = b
      · left; rw [htb]
      · right
        rw [mem_tails5_iff]
        by_cases htu : t = cSucc a
        · rw [htu]
          exact Or.inr (Or.inl hmem2)
        by_cases htj : t = jn
        · rw [htj]
          exact Or.inr (Or.inr (Or.inr (Or.inl hmem4)))
        have hpt_ne_b : pos a t ≠ pos a b := by
          intro hp
          exact htb (pos_injective a hp)
        have hpt_ne_u1 : pos a t ≠ 1 := by
          intro hp
          exact htu (pos_injective a (by rw [hp, hu1_pos]))
        by_cases hlow : pos a t < pos a b
        · by_cases hpt0 : pos a t = 0
          · have hta : t = a := pos_injective a (by rw [hpt0, pos_self])
            by_cases hjna : jn = a
            · exact absurd (hta.trans hjna.symm) htj
            · rw [hta]
              exact Or.inr (Or.inr (Or.inr (Or.inr
                ((hW5tail a).mpr ⟨hjna, Or.inr (by rw [pos_self])⟩))))
          · have hpt_ge1 : 1 ≤ pos a t := Nat.one_le_iff_ne_zero.mpr hpt0
            have hpt_gt1 : 1 < pos a t :=
              lt_of_le_of_ne hpt_ge1 (Ne.symm hpt_ne_u1)
            by_cases htw1 : t = cPred b
            · refine Or.inr (Or.inr (Or.inl ?_))
              exact (hWtail t).mpr (Or.inr (Or.inl htw1))
            by_cases htx : t = x
            · refine Or.inr (Or.inr (Or.inl ?_))
              exact (hWtail t).mpr (Or.inr (Or.inr htx))
            have hle_b2 : pos a t ≤ pos a b - 2 := by
              have hltw1 : pos a t < pos a (cPred b) := by
                refine lt_of_le_of_ne ?_ (fun hp => htw1 (pos_injective a hp))
                rw [hw1_pos]
                omega
              rw [hw1_pos] at hltw1
              omega
            have hin : InInner a b t := by
              have hpt2 : 2 ≤ pos a t := by omega
              have hsum : pos a t + 2 ≤ pos a b := by omega
              refine ⟨hd4, hpt2, hsum⟩
            refine Or.inr (Or.inr (Or.inl ?_))
            exact (hWtail t).mpr (Or.inl ⟨hin, htx⟩)
        · have hge_b : pos a b ≤ pos a t := le_of_not_gt hlow
          have hgt_b : pos a b < pos a t :=
            lt_of_le_of_ne hge_b (Ne.symm hpt_ne_b)
          by_cases hjna : jn = a
          · refine Or.inl ((hW1inf t).mpr ⟨hgt_b, ?_⟩)
            rw [hjn_a_pj hjna]
            have hltL : pos a t < L := pos_lt a t
            omega
          · by_cases hltjn : pos a t < pos a jn
            · refine Or.inl ((hW1inf t).mpr ⟨hgt_b, ?_⟩)
              rw [hjna_pj hjna]
              omega
            · have hge_jn : pos a jn ≤ pos a t := le_of_not_gt hltjn
              have hne_jn : pos a jn ≠ pos a t := by
                intro hp
                exact htj (pos_injective a hp).symm
              have hgt_jn : pos a jn < pos a t :=
                lt_of_le_of_ne hge_jn hne_jn
              exact Or.inr (Or.inr (Or.inr (Or.inr
                ((hW5tail t).mpr ⟨hjna, Or.inl hgt_jn⟩))))
    have hnoH : ∀ u, u = cyc b ∨ u ∈ C.tails.flatten → u ∉ H := by
      intro u hu huH
      rcases hu with hu | hu
      · rw [hu] at huH
        exact hdisj (cyc b) huH b rfl
      · rw [mem_tails5_iff] at hu
        rcases hu with h1 | hrest
        · exact cycSegWalk_support_not_mem_H hc hdisj b (cPred jn) u
            (List.mem_of_mem_tail h1) huH
        rcases hrest with h2 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints Bj.symm
            ⟨cPred jn, rfl⟩ ⟨cSucc a, rfl⟩ hdisj u
            (List.mem_of_mem_tail h2) huH
        rcases hrest with h3 | hrest
        · exact hWnoH u (List.mem_of_mem_tail h3) huH
        rcases hrest with h4 | h5
        · exact arc_support_not_mem_H_of_cycle_endpoints B
            ⟨x, rfl⟩ ⟨jn, rfl⟩ hdisj u
            (List.mem_of_mem_tail h4) huH
        · apply cycSegWalk_support_not_mem_H hc hdisj jn a u
          · simpa [W5] using List.mem_of_mem_tail h5
          · exact huH
    exact false_of_spanning_chain hmax hconn hdisj hnext.att_b hnext.att_a hnext.ne.symm C
      hAll hPair hsnot hcover hnoH
  · subst y
    let W1 : G.Walk (cyc jn) (cyc a) := cycSegWalk hc jn a
    let W2 : G.Walk (cyc a) (cyc x) := B.symm.p
    let W3 : G.Walk (cyc x) (cyc (cSucc a)) := W.reverse
    let W4 : G.Walk (cyc (cSucc a)) (cyc (cPred jn)) := Bj.p
    let W5 : G.Walk (cyc (cPred jn)) (cyc b) :=
      (cycSegWalk hc b (cPred jn)).reverse
    have hW1p : W1.IsPath := cycSegWalk_isPath hc jn a
    have hW2p : W2.IsPath := B.symm.isPath
    have hW3p : W3.IsPath := hWp.reverse
    have hW4p : W4.IsPath := Bj.isPath
    have hW5p : W5.IsPath := (cycSegWalk_isPath hc b (cPred jn)).reverse
    have hW5inf : ∀ t : Fin L, cyc t ∈ W5.support.tail ↔
        pos a b ≤ pos a t ∧ pos a t < pos a (cPred jn) := by
      intro t
      exact mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hwj_ge_b
    have hW1empty : jn = a → W1.support.tail = [] := by
      intro hjna
      subst jn
      have hnil : W1 = Walk.nil := by
        rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
        simpa [W1] using cycSegWalk_self hc a
      simp [hnil]
    have hW1tail : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
        jn ≠ a ∧ (pos a jn < pos a t ∨ pos a t ≤ 0) := by
      intro t
      by_cases hjna : jn = a
      · rw [hW1empty hjna]
        constructor
        · intro h
          exact absurd h (by simp)
        · rintro ⟨hne, -⟩
          exact absurd hjna hne
      · have hpos0 : pos a a < pos a jn := by
          rw [pos_self]
          exact hjna_pos hjna
        have h := mem_cycSegWalk_tail_pos_of_gt hc (base := a)
          (u := jn) (v := a) (t := t) hpos0
        have hpa : pos a a = 0 := pos_self a
        rw [hpa] at h
        constructor
        · intro hm
          exact ⟨hjna, h.mp hm⟩
        · rintro ⟨-, hh⟩
          exact h.mpr hh
    have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_tail_mem_Cmem hc jn a hu
    have hW3C : ∀ u ∈ W3.support.tail, Cmem cyc u := hWrevtailC
    have hW5C : ∀ u ∈ W5.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_reverse_tail_mem_Cmem hc b (cPred jn) hu
    have hmem2 : cyc x ∈ W2.support.tail := by
      refine arc_end_mem_tail B.symm ?_
      intro hEq
      have hp := congrArg (pos a) (hcyc hEq)
      rw [pos_self] at hp
      have hpx := hpx2
      omega
    have hmem4 : cyc (cPred jn) ∈ W4.support.tail :=
      arc_end_mem_tail Bj huiwj
    have D12 : W1.support.tail.Disjoint W2.support.tail := by
      by_cases hjna : jn = a
      · rw [hW1empty hjna]
        exact List.disjoint_nil_left _
      · apply list_disjoint_symm
        refine arc_tail_disjoint_of_tail_C B.symm hxC hW1C ?_
        intro hm
        have h1 := (hW1tail x).mp hm
        have hpx := hpx3
        omega
    have D13 : W1.support.tail.Disjoint W3.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW3C ?_
      intro t h1 h3
      by_cases hjna : jn = a
      · rw [hW1empty hjna] at h1
        simp at h1
      · have p1 := (hW1tail t).mp h1
        have p3 := (hWrevtail t).mp h3
        have hle := hjn_le_b p1.1
        have hor := p1.2
        rcases p3 with htu | ⟨hin, -⟩ | hw
        · rw [htu, hu1_pos] at hor
          omega
        · have hp1 : 2 ≤ pos a t := hin.2.1
          have hp2 : pos a t + 2 ≤ pos a b := hin.2.2
          omega
        · rw [hw, hw1_pos] at hor
          omega
    have D14 : W1.support.tail.Disjoint W4.support.tail := by
      by_cases hjna : jn = a
      · rw [hW1empty hjna]
        exact List.disjoint_nil_left _
      · apply list_disjoint_symm
        refine arc_tail_disjoint_of_tail_C Bj hwjC hW1C ?_
        intro hm
        have h1 := (hW1tail (cPred jn)).mp hm
        have hpj := hjna_pj h1.1
        have hposj := hjna_pos h1.1
        have hge := hwj_ge_b
        omega
    have D15 : W1.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW5C ?_
      intro t h1 h5
      by_cases hjna : jn = a
      · rw [hW1empty hjna] at h1
        simp at h1
      · have p1 := (hW1tail t).mp h1
        have p5 := (hW5inf t).mp h5
        rw [hjna_pj p1.1] at p5
        omega
    have D23 : W2.support.tail.Disjoint W3.support.tail := by
      refine arc_tail_disjoint_of_tail_C B.symm hxC hW3C ?_
      exact start_not_mem_tail hW3p
    have D24 : W2.support.tail.Disjoint W4.support.tail := by
      refine arc_tail_disjoint_of_consec_starts hmax hxC hwjC hx_wj B.symm Bj
    have D25 : W2.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C B.symm hxC hW5C ?_
      intro hm
      have p5 := (hW5inf x).mp hm
      have hpx := hpx3
      omega
    have D34 : W3.support.tail.Disjoint W4.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C Bj hwjC hW3C ?_
      intro hm
      have p3 := (hWrevtail (cPred jn)).mp hm
      rcases p3 with htu | ⟨hin, -⟩ | hw
      · have hp := congrArg (pos a) htu
        rw [hu1_pos] at hp
        have hge := hwj_ge_b
        omega
      · have hp1 : 2 ≤ pos a (cPred jn) := hin.2.1
        have hp2 : pos a (cPred jn) + 2 ≤ pos a b := hin.2.2
        have hge := hwj_ge_b
        omega
      · have hp := congrArg (pos a) hw
        rw [hw1_pos] at hp
        have hge := hwj_ge_b
        omega
    have D35 : W3.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW3C hW5C ?_
      intro t h3 h5
      have p3 := (hWrevtail t).mp h3
      have p5 := (hW5inf t).mp h5
      rcases p3 with htu | ⟨hin, -⟩ | hw
      · rw [htu, hu1_pos] at p5
        omega
      · have hp1 : 2 ≤ pos a t := hin.2.1
        have hp2 : pos a t + 2 ≤ pos a b := hin.2.2
        omega
      · rw [hw, hw1_pos] at p5
        omega
    have D45 : W4.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bj hwjC hW5C ?_
      exact start_not_mem_tail hW5p
    let C : Chain V G (cyc jn) (cyc b) :=
      Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
        (Chain.cons W5 (Chain.nil (G := G) (cyc b))))))
    have hAll : C.AllPath :=
      ⟨hW1p, hW2p, hW3p, hW4p, hW5p, trivial⟩
    have hPair : C.PairTail :=
      chain5_pairTail W1 W2 W3 W4 W5
        D12 D13 D14 D15 D23 D24 D25 D34 D35 D45
    have hsnot : cyc jn ∉ C.tails.flatten := by
      intro hm
      rw [mem_tails5_iff] at hm
      rcases hm with h1 | hrest
      · by_cases hjna : jn = a
        · rw [hW1empty hjna] at h1
          simp at h1
        · have p1 := (hW1tail jn).mp h1
          have hle := hjn_le_b p1.1
          have hpos : 0 < pos a jn := hjna_pos p1.1
          omega
      rcases hrest with h2 | hrest
      · have hEq := arc_Cmem_of_mem_tail B.symm hxC h2 ⟨jn, rfl⟩
        have hp := congrArg (pos a) (hcyc hEq)
        have hpx := hpx3
        by_cases hjna : jn = a
        · rw [hjna, pos_self] at hp
          omega
        · have hle := hjn_le_b hjna
          omega
      rcases hrest with h3 | hrest
      · have p3 := (hWrevtail jn).mp h3
        rcases p3 with htu | ⟨hin, -⟩ | hw
        · have hp := congrArg (pos a) htu
          rw [hu1_pos] at hp
          by_cases hjna : jn = a
          · rw [hjna, pos_self] at hp
            omega
          · have hle := hjn_le_b hjna
            omega
        · have hp1 : 2 ≤ pos a jn := hin.2.1
          have hp2 : pos a jn + 2 ≤ pos a b := hin.2.2
          by_cases hjna : jn = a
          · rw [hjna, pos_self] at hp1
            omega
          · have hle := hjn_le_b hjna
            omega
        · have hp := congrArg (pos a) hw
          rw [hw1_pos] at hp
          by_cases hjna : jn = a
          · rw [hjna, pos_self] at hp
            omega
          · have hle := hjn_le_b hjna
            omega
      rcases hrest with h4 | h5
      · have hEq := arc_Cmem_of_mem_tail Bj hwjC h4 ⟨jn, rfl⟩
        have hp := congrArg (pos a) (hcyc hEq)
        by_cases hjna : jn = a
        · rw [hjna] at hp
          rw [pos_self, pos_cPred_self hL a] at hp
          omega
        · rw [hjna_pj hjna] at hp
          omega
      · have p5 := (hW5inf jn).mp h5
        by_cases hjna : jn = a
        · have hle := p5.1
          rw [hjna, pos_self] at hle
          omega
        · rw [hjna_pj hjna] at p5
          omega
    have hcover : ∀ t : Fin L, cyc t = cyc jn ∨ cyc t ∈ C.tails.flatten := by
      intro t
      by_cases htj : t = jn
      · left; rw [htj]
      · right
        rw [mem_tails5_iff]
        by_cases htx : t = x
        · rw [htx]
          exact Or.inr (Or.inl hmem2)
        by_cases htwj : t = cPred jn
        · rw [htwj]
          exact Or.inr (Or.inr (Or.inr (Or.inl hmem4)))
        by_cases htw1 : t = cPred b
        · refine Or.inr (Or.inr (Or.inl ?_))
          exact (hWrevtail t).mpr (Or.inr (Or.inr htw1))
        by_cases htu : t = cSucc a
        · refine Or.inr (Or.inr (Or.inl ?_))
          exact (hWrevtail t).mpr (Or.inl htu)
        have hpt_ne_jn : pos a t ≠ pos a jn := by
          intro hp
          exact htj (pos_injective a hp)
        have hpt_ne_x : pos a t ≠ pos a x := by
          intro hp
          exact htx (pos_injective a hp)
        have hpt_ne_w1 : pos a t ≠ pos a (cPred b) := by
          intro hp
          exact htw1 (pos_injective a hp)
        have hpt_ne_wj : pos a t ≠ pos a (cPred jn) := by
          intro hp
          exact htwj (pos_injective a hp)
        by_cases hpt0 : pos a t = 0
        · have hta : t = a := pos_injective a (by rw [hpt0, pos_self])
          by_cases hjna : jn = a
          · exact absurd (hta.trans hjna.symm) htj
          · rw [hta]
            exact Or.inl ((hW1tail a).mpr ⟨hjna, Or.inr (by rw [pos_self])⟩)
        · have hpt_ge1 : 1 ≤ pos a t := Nat.one_le_iff_ne_zero.mpr hpt0
          by_cases hlow : pos a t < pos a b
          · have hpt_ne_u1 : pos a t ≠ 1 := by
              intro hp
              exact htu (pos_injective a (by rw [hp, hu1_pos]))
            have hpt_gt1 : 1 < pos a t :=
              lt_of_le_of_ne hpt_ge1 (Ne.symm hpt_ne_u1)
            have hle_b2 : pos a t ≤ pos a b - 2 := by
              have hltw1 : pos a t < pos a (cPred b) := by
                refine lt_of_le_of_ne ?_ (fun hp => htw1 (pos_injective a hp))
                rw [hw1_pos]
                omega
              rw [hw1_pos] at hltw1
              omega
            have hin : InInner a b t := by
              have hpt2 : 2 ≤ pos a t := by omega
              have hsum : pos a t + 2 ≤ pos a b := by omega
              refine ⟨hd4, hpt2, hsum⟩
            refine Or.inr (Or.inr (Or.inl ?_))
            exact (hWrevtail t).mpr (Or.inr (Or.inl ⟨hin, htx⟩))
          · have hge_b : pos a b ≤ pos a t := le_of_not_gt hlow
            by_cases hltwj : pos a t < pos a (cPred jn)
            · refine Or.inr (Or.inr (Or.inr (Or.inr ((hW5inf t).mpr ⟨hge_b, hltwj⟩))))
            · have hgtwj : pos a (cPred jn) < pos a t :=
                lt_of_le_of_ne (le_of_not_gt hltwj) (Ne.symm hpt_ne_wj)
              by_cases hjna : jn = a
              · have hwjL := hjn_a_pj hjna
                have hltL := pos_lt a t
                omega
              · rw [hjna_pj hjna] at hgtwj
                have hge_jn : pos a jn ≤ pos a t := by omega
                have hgt_jn : pos a jn < pos a t :=
                  lt_of_le_of_ne hge_jn (Ne.symm hpt_ne_jn)
                exact Or.inl ((hW1tail t).mpr ⟨hjna, Or.inl hgt_jn⟩)
    have hnoH : ∀ u, u = cyc jn ∨ u ∈ C.tails.flatten → u ∉ H := by
      intro u hu huH
      rcases hu with hu | hu
      · rw [hu] at huH
        exact hdisj (cyc jn) huH jn rfl
      · rw [mem_tails5_iff] at hu
        rcases hu with h1 | hrest
        · apply cycSegWalk_support_not_mem_H hc hdisj jn a u
          · simpa [W1] using List.mem_of_mem_tail h1
          · exact huH
        rcases hrest with h2 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints B.symm
            ⟨a, rfl⟩ ⟨x, rfl⟩ hdisj u
            (List.mem_of_mem_tail h2) huH
        rcases hrest with h3 | hrest
        · apply hWnoH u
          · have := List.mem_of_mem_tail h3
            simpa [W3] using this
          · exact huH
        rcases hrest with h4 | h5
        · exact arc_support_not_mem_H_of_cycle_endpoints Bj
            ⟨cSucc a, rfl⟩ ⟨cPred jn, rfl⟩ hdisj u
            (List.mem_of_mem_tail h4) huH
        · apply cycSegWalk_support_not_mem_H hc hdisj b (cPred jn) u
          · simpa [W5] using List.mem_of_mem_tail h5
          · exact huH
    exact false_of_spanning_chain hmax hconn hdisj hnextj.att_b hnext.att_b hjn_ne_b C
      hAll hPair hsnot hcover hnoH

set_option maxHeartbeats 2000000 in
/-- Clause (8), interior case with `pos a b = 4`. -/
lemma lemma5_8_interior4 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hja : j ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (Bj : Arc G cyc H (cyc (cSucc a)) (cyc (cPred jn)))
    (hx : InInner a b (cSucc (cSucc a)))
    (hb4 : pos a b = 4)
    (B : Arc G cyc H (cyc (cSucc (cSucc a))) (cyc y))
    (hy : y = jn ∨ y = a) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let X : Fin L := cSucc (cSucc a)
  have hpx2 : pos a X = 2 := by
    have h1 : 2 ≤ pos a X := hx.2.1
    have h2 : pos a X + 2 ≤ pos a b := hx.2.2
    rw [hb4] at h2
    omega
  have hd2 : 2 ≤ pos a b := by omega
  have hpb_pos : 0 < pos a b := by omega
  have hb_lt_L : pos a b < L := pos_lt a b
  have hu1_pos : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hw1p3 : pos a (cPred b) = 3 := by rw [hw1_pos, hb4]
  have hjn_ne_b : jn ≠ b := IsNextAtt.att_b_ne_of_ne_att_a hnext hnextj hja
  have hjn_le_b : jn ≠ a → pos a b ≤ pos a jn := by
    intro hjna
    have := hnext.min hnextj.att_b hjna
    simpa [pos] using this
  have hjna_pj : jn ≠ a → pos a (cPred jn) = pos a jn - 1 := by
    intro hjna
    exact pos_cPred_of_ne (base := a) (a := jn) (Ne.symm hjna)
  have hjn_a_pj : jn = a → pos a (cPred jn) = L - 1 := by
    intro hjna
    rw [hjna]
    exact pos_cPred_self hL a
  have hwj_ge_b : pos a b ≤ pos a (cPred jn) := by
    by_cases hjna : jn = a
    · rw [hjn_a_pj hjna]
      omega
    · rw [hjna_pj hjna]
      have hle := hjn_le_b hjna
      have hne : pos a jn ≠ pos a b := fun h => hjn_ne_b.symm (pos_injective a h.symm)
      omega
  have hjna_pos : jn ≠ a → 0 < pos a jn := by
    intro hjna
    have hle := hjn_le_b hjna
    omega
  have hxC : Cmem cyc (cyc X) := ⟨X, rfl⟩
  have hw1C : Cmem cyc (cyc (cPred b)) := ⟨cPred b, rfl⟩
  have hwjC : Cmem cyc (cyc (cPred jn)) := ⟨cPred jn, rfl⟩
  have hu1C : Cmem cyc (cyc (cSucc a)) := ⟨cSucc a, rfl⟩
  have haC : Cmem cyc (cyc a) := ⟨a, rfl⟩
  have hbC : Cmem cyc (cyc b) := ⟨b, rfl⟩
  have huiwj : cyc (cSucc a) ≠ cyc (cPred jn) := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hu1_pos] at hp
    have hge := hwj_ge_b
    rw [hb4] at hge
    omega
  have huiw1 : cyc (cSucc a) ≠ cyc (cPred b) := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hu1_pos, hw1p3] at hp
    omega
  have hw1u1 : cyc (cPred b) ≠ cyc (cSucc a) := huiw1.symm
  have hne_w1_wj : cyc (cPred b) ≠ cyc (cPred jn) := by
    intro hEq
    have h := cPred_injective' (hcyc hEq)
    exact hjn_ne_b h.symm
  have hwj_ne_w1 : cyc (cPred jn) ≠ cyc (cPred b) := hne_w1_wj.symm
  have hui_x : cyc (cSucc a) ≠ cyc X := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hu1_pos, hpx2] at hp
    omega
  have hx_u1 : cyc X ≠ cyc (cSucc a) := hui_x.symm
  have hw1_x : cyc (cPred b) ≠ cyc X := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hw1p3, hpx2] at hp
    omega
  have hx_w1 : cyc X ≠ cyc (cPred b) := hw1_x.symm
  have hx_wj : cyc X ≠ cyc (cPred jn) := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hpx2] at hp
    have hge := hwj_ge_b
    rw [hb4] at hge
    omega
  have hx_jn : cyc X ≠ cyc jn := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hpx2] at hp
    by_cases hjna : jn = a
    · rw [hjna, pos_self] at hp
      omega
    · have hle := hjn_le_b hjna
      rw [hb4] at hle
      omega
  have hw1_jn : cyc (cPred b) ≠ cyc jn := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hw1p3] at hp
    by_cases hjna : jn = a
    · rw [hjna, pos_self] at hp
      omega
    · have hle := hjn_le_b hjna
      rw [hb4] at hle
      omega
  have hui_jn : cyc (cSucc a) ≠ cyc jn := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hu1_pos] at hp
    by_cases hjna : jn = a
    · rw [hjna, pos_self] at hp
      omega
    · have hle := hjn_le_b hjna
      rw [hb4] at hle
      omega
  let E : Arc G cyc H (cyc (cPred b)) (cyc X) :=
    Arc.of_adj (adj_w1_inner hmax hconn hdisj hnext halpha B0 hx)
  have hEtail : E.p.support.tail = [cyc X] := by
    simp [E, Arc.of_adj, Walk.support_cons, Walk.support_nil]
  have hErevtail : E.symm.p.support.tail = [cyc (cPred b)] := by
    have hsup : E.symm.p.support = [cyc X, cyc (cPred b)] := by
      simp [Arc.symm, E, Arc.of_adj, Walk.support_cons, Walk.support_nil]
    rw [hsup]
    rfl
  have hEC : ∀ u ∈ E.p.support.tail, Cmem cyc u := by
    intro u hu
    rw [hEtail] at hu
    rw [List.mem_singleton] at hu
    rw [hu]
    exact hxC
  have hErevC : ∀ u ∈ E.symm.p.support.tail, Cmem cyc u := by
    intro u hu
    rw [hErevtail] at hu
    rw [List.mem_singleton] at hu
    rw [hu]
    exact hw1C
  rcases hy with hy | hy
  · subst y
    let W1 : G.Walk (cyc b) (cyc (cPred jn)) := cycSegWalk hc b (cPred jn)
    let W2 : G.Walk (cyc (cPred jn)) (cyc (cSucc a)) := Bj.symm.p
    let W3 : G.Walk (cyc (cSucc a)) (cyc (cPred b)) := B0.p
    let W4 : G.Walk (cyc (cPred b)) (cyc X) := E.p
    let W5 : G.Walk (cyc X) (cyc jn) := B.p
    let W6 : G.Walk (cyc jn) (cyc a) := cycSegWalk hc jn a
    have hW1p : W1.IsPath := cycSegWalk_isPath hc b (cPred jn)
    have hW2p : W2.IsPath := Bj.symm.isPath
    have hW3p : W3.IsPath := B0.isPath
    have hW4p : W4.IsPath := E.isPath
    have hW5p : W5.IsPath := B.isPath
    have hW6p : W6.IsPath := cycSegWalk_isPath hc jn a
    have hW1inf : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
        pos a b < pos a t ∧ pos a t ≤ pos a (cPred jn) := by
      intro t
      exact mem_cycSegWalk_tail_pos_of_le hc (base := a) hwj_ge_b
    have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_tail_mem_Cmem hc b (cPred jn) hu
    have hW6C : ∀ u ∈ W6.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_tail_mem_Cmem hc jn a hu
    have hW6empty : jn = a → W6.support.tail = [] := by
      intro hjna
      subst jn
      have hnil : W6 = Walk.nil := by
        rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
        simpa [W6] using cycSegWalk_self hc a
      simp [hnil]
    have hW6tail : ∀ t : Fin L, cyc t ∈ W6.support.tail ↔
        jn ≠ a ∧ (pos a jn < pos a t ∨ pos a t ≤ 0) := by
      intro t
      by_cases hjna : jn = a
      · rw [hW6empty hjna]
        constructor
        · intro h
          exact absurd h (by simp)
        · rintro ⟨hne, -⟩
          exact absurd hjna hne
      · have hpos0 : pos a a < pos a jn := by
          rw [pos_self]
          exact hjna_pos hjna
        have h := mem_cycSegWalk_tail_pos_of_gt hc (base := a)
          (u := jn) (v := a) (t := t) hpos0
        have hpa : pos a a = 0 := pos_self a
        rw [hpa] at h
        constructor
        · intro hm
          exact ⟨hjna, h.mp hm⟩
        · rintro ⟨-, hh⟩
          exact h.mpr hh
    have hmem2 : cyc (cSucc a) ∈ W2.support.tail :=
      arc_end_mem_tail Bj.symm huiwj.symm
    have hmem3 : cyc (cPred b) ∈ W3.support.tail :=
      arc_end_mem_tail B0 huiw1
    have hmem4 : cyc X ∈ W4.support.tail := by
      rw [show W4.support.tail = [cyc X] from hEtail]
      simp
    have hmem5 : cyc jn ∈ W5.support.tail :=
      arc_end_mem_tail B hx_jn
    have D12 : W1.support.tail.Disjoint W2.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C Bj.symm hu1C hW1C ?_
      intro hm
      have hp := (hW1inf (cSucc a)).mp hm
      rw [hu1_pos] at hp
      omega
    have D13 : W1.support.tail.Disjoint W3.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C B0 hw1C hW1C ?_
      intro hm
      have hp := (hW1inf (cPred b)).mp hm
      rw [hw1p3] at hp
      omega
    have D14 : W1.support.tail.Disjoint W4.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C E hxC hW1C ?_
      intro hm
      have hp := (hW1inf X).mp hm
      rw [hpx2] at hp
      omega
    have D15 : W1.support.tail.Disjoint W5.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C B ⟨jn, rfl⟩ hW1C ?_
      intro hm
      have hp := (hW1inf jn).mp hm
      by_cases hjna : jn = a
      · rw [hjna, pos_self] at hp
        omega
      · rw [hjna_pj hjna] at hp
        omega
    have D16 : W1.support.tail.Disjoint W6.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW6C ?_
      intro t h1 h6
      have p1 := (hW1inf t).mp h1
      have p6 := (hW6tail t).mp h6
      have hpj := hjna_pj p6.1
      omega
    have D23 : W2.support.tail.Disjoint W3.support.tail := by
      refine arc_tail_disjoint_of_no_share_interior Bj.symm B0 hu1C hw1C huiw1 ?_
      intro z hz2 hz2wj hz2ui hz3 hz3u1 hz3w1
      have hzBj : z ∈ Bj.p.support := by simpa [Arc.symm] using hz2
      have hC2 : Arc G cyc H (cyc (cPred jn)) (cyc (cPred b)) :=
        arc_between_ends_of_share_interior Bj B0 hzBj hz2ui hz2wj hz3 hz3u1 hz3w1
      exact no_arc_WPred_distinct hmax hconn hdisj hjn_ne_b hnextj.att_b hnext.att_b hC2
    have D24 : W2.support.tail.Disjoint W4.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bj.symm hu1C hEC ?_
      intro hm
      rw [hEtail] at hm
      rw [List.mem_singleton] at hm
      exact hui_x hm
    have D25 : W2.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_no_share_interior Bj.symm B hu1C ⟨jn, rfl⟩ hui_jn ?_
      intro z hz2 hz2wj hz2ui hz5 hz5x hz5jn
      have hArc : Arc G cyc H (cyc (cPred jn)) (cyc X) :=
        arc_between_starts_of_share_interior Bj.symm B hz2 hz2wj hz2ui hz5 hz5x hz5jn
      exact no_arc_inner_to_WPred_other hmax hconn hdisj hnext halpha B0 hx
        (mem_WPred.mpr ⟨jn, hnextj.att_b, rfl⟩) hwj_ne_w1 hArc.symm
    have D26 : W2.support.tail.Disjoint W6.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bj.symm hu1C hW6C ?_
      intro hm
      by_cases hjna : jn = a
      · rw [hW6empty hjna] at hm
        simp at hm
      · have h6 := (hW6tail (cSucc a)).mp hm
        rw [hu1_pos] at h6
        have hle := hjn_le_b h6.1
        rw [hb4] at hle
        omega
    have D34 : W3.support.tail.Disjoint W4.support.tail := by
      refine arc_tail_disjoint_of_tail_C B0 hw1C hEC ?_
      intro hm
      rw [hEtail] at hm
      rw [List.mem_singleton] at hm
      exact hw1_x hm
    have D35 : W3.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_no_share_interior B0 B hw1C ⟨jn, rfl⟩ hw1_jn ?_
      intro z hz3 hz3u1 hz3w1 hz5 hz5x hz5jn
      exact false_of_arc_share_interior_of_consec hmax (i := cSucc a) B0 B
        hz3 hz3u1 hz3w1 hz5 hz5x hz5jn
    have D36 : W3.support.tail.Disjoint W6.support.tail := by
      refine arc_tail_disjoint_of_tail_C B0 hw1C hW6C ?_
      intro hm
      by_cases hjna : jn = a
      · rw [hW6empty hjna] at hm
        simp at hm
      · have h6 := (hW6tail (cPred b)).mp hm
        rw [hw1p3] at h6
        have hle := hjn_le_b h6.1
        rw [hb4] at hle
        omega
    have D45 : W4.support.tail.Disjoint W5.support.tail := by
      rw [List.disjoint_left]
      intro z hz4 hz5
      have hzX : z = cyc X := by
        rw [show W4.support.tail = [cyc X] from hEtail] at hz4
        simpa using hz4
      rw [hzX] at hz5
      exact start_not_mem_tail B.isPath hz5
    have D46 : W4.support.tail.Disjoint W6.support.tail := by
      refine arc_tail_disjoint_of_tail_C E hxC hW6C ?_
      intro hm
      by_cases hjna : jn = a
      · rw [hW6empty hjna] at hm
        simp at hm
      · have h6 := (hW6tail X).mp hm
        rw [hpx2] at h6
        have hle := hjn_le_b h6.1
        rw [hb4] at hle
        omega
    have D56 : W5.support.tail.Disjoint W6.support.tail := by
      refine arc_tail_disjoint_of_tail_C B ⟨jn, rfl⟩ hW6C ?_
      exact start_not_mem_tail hW6p
    let C : Chain V G (cyc b) (cyc a) :=
      Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
        (Chain.cons W5 (Chain.cons W6 (Chain.nil (G := G) (cyc a)))))))
    have hAll : C.AllPath :=
      ⟨hW1p, hW2p, hW3p, hW4p, hW5p, hW6p, trivial⟩
    have hPair : C.PairTail :=
      chain6_pairTail W1 W2 W3 W4 W5 W6
        D12 D13 D14 D15 D16 D23 D24 D25 D26 D34 D35 D36 D45 D46 D56
    have hsnot : cyc b ∉ C.tails.flatten := by
      intro hm
      rw [mem_tails6_iff] at hm
      rcases hm with h1 | hrest
      · have hp := (hW1inf b).mp h1
        omega
      rcases hrest with h2 | hrest
      · have hEq := arc_Cmem_of_mem_tail Bj.symm hu1C h2 ⟨b, rfl⟩
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hu1_pos] at hp
        omega
      rcases hrest with h3 | hrest
      · have hEq := arc_Cmem_of_mem_tail B0 hw1C h3 ⟨b, rfl⟩
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hw1p3] at hp
        omega
      rcases hrest with h4 | hrest
      · have hz4 := h4
        rw [show W4.support.tail = [cyc X] from hEtail] at hz4
        rw [List.mem_singleton] at hz4
        have hp := congrArg (pos a) (hcyc hz4)
        rw [hb4, hpx2] at hp
        omega
      rcases hrest with h5 | h6
      · have hEq := arc_Cmem_of_mem_tail B ⟨jn, rfl⟩ h5 ⟨b, rfl⟩
        exact hjn_ne_b (hcyc hEq).symm
      · have p6 := (hW6tail b).mp h6
        have hle := hjn_le_b p6.1
        rw [hb4] at hle
        omega
    have hcover : ∀ t : Fin L, cyc t = cyc b ∨ cyc t ∈ C.tails.flatten := by
      intro t
      by_cases htb : t = b
      · left
        rw [htb]
      · right
        rw [mem_tails6_iff]
        by_cases htu : t = cSucc a
        · rw [htu]
          exact Or.inr (Or.inl hmem2)
        by_cases htw1 : t = cPred b
        · rw [htw1]
          exact Or.inr (Or.inr (Or.inl hmem3))
        by_cases htx : t = X
        · rw [htx]
          exact Or.inr (Or.inr (Or.inr (Or.inl hmem4)))
        by_cases htj : t = jn
        · rw [htj]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem5))))
        have hpt_ne_b : pos a t ≠ pos a b := by
          intro hp
          exact htb (pos_injective a hp)
        have hpt_ne_u1 : pos a t ≠ 1 := by
          intro hp
          exact htu (pos_injective a (by rw [hp, hu1_pos]))
        have hpt_ne_w1 : pos a t ≠ 3 := by
          intro hp
          exact htw1 (pos_injective a (by rw [hp, hw1p3]))
        have hpt_ne_x : pos a t ≠ 2 := by
          intro hp
          exact htx (pos_injective a (by rw [hp, hpx2]))
        by_cases hlow : pos a t < pos a b
        · by_cases hpt0 : pos a t = 0
          · have hta : t = a := pos_injective a (by rw [hpt0, pos_self])
            by_cases hjna : jn = a
            · exact absurd (hta.trans hjna.symm) htj
            · rw [hta]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ((hW6tail a).mpr ⟨hjna, Or.inr (by rw [pos_self])⟩)))))
          · have hpt_ge1 : 1 ≤ pos a t := Nat.one_le_iff_ne_zero.mpr hpt0
            have hvals : pos a t = 1 ∨ pos a t = 2 ∨ pos a t = 3 := by
              rw [hb4] at hlow
              omega
            rcases hvals with h | h | h
            · exact absurd h hpt_ne_u1
            · exact absurd h hpt_ne_x
            · exact absurd h hpt_ne_w1
        · have hge_b : pos a b ≤ pos a t := le_of_not_gt hlow
          have hgt_b : pos a b < pos a t :=
            lt_of_le_of_ne hge_b (Ne.symm hpt_ne_b)
          by_cases hjna : jn = a
          · refine Or.inl ((hW1inf t).mpr ⟨hgt_b, ?_⟩)
            rw [hjn_a_pj hjna]
            have hltL : pos a t < L := pos_lt a t
            omega
          · by_cases hltjn : pos a t < pos a jn
            · refine Or.inl ((hW1inf t).mpr ⟨hgt_b, ?_⟩)
              rw [hjna_pj hjna]
              omega
            · have hge_jn : pos a jn ≤ pos a t := le_of_not_gt hltjn
              have hne_jn : pos a jn ≠ pos a t := by
                intro hp
                exact htj (pos_injective a hp).symm
              have hgt_jn : pos a jn < pos a t :=
                lt_of_le_of_ne hge_jn hne_jn
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ((hW6tail t).mpr ⟨hjna, Or.inl hgt_jn⟩)))))
    have hnoH : ∀ u, u = cyc b ∨ u ∈ C.tails.flatten → u ∉ H := by
      intro u hu huH
      rcases hu with hu | hu
      · rw [hu] at huH
        exact hdisj (cyc b) huH b rfl
      · rw [mem_tails6_iff] at hu
        rcases hu with h1 | hrest
        · exact cycSegWalk_support_not_mem_H hc hdisj b (cPred jn) u
            (List.mem_of_mem_tail h1) huH
        rcases hrest with h2 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints Bj.symm
            ⟨cPred jn, rfl⟩ ⟨cSucc a, rfl⟩ hdisj u
            (List.mem_of_mem_tail h2) huH
        rcases hrest with h3 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints B0
            ⟨cSucc a, rfl⟩ ⟨cPred b, rfl⟩ hdisj u
            (List.mem_of_mem_tail h3) huH
        rcases hrest with h4 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints E
            ⟨cPred b, rfl⟩ ⟨X, rfl⟩ hdisj u
            (List.mem_of_mem_tail h4) huH
        rcases hrest with h5 | h6
        · exact arc_support_not_mem_H_of_cycle_endpoints B
            ⟨X, rfl⟩ ⟨jn, rfl⟩ hdisj u
            (List.mem_of_mem_tail h5) huH
        · apply cycSegWalk_support_not_mem_H hc hdisj jn a u
          · simpa [W6] using List.mem_of_mem_tail h6
          · exact huH
    exact false_of_spanning_chain hmax hconn hdisj hnext.att_b hnext.att_a hnext.ne.symm C
      hAll hPair hsnot hcover hnoH
  · subst y
    let W1 : G.Walk (cyc jn) (cyc a) := cycSegWalk hc jn a
    let W2 : G.Walk (cyc a) (cyc X) := B.symm.p
    let W3 : G.Walk (cyc X) (cyc (cPred b)) := E.symm.p
    let W4 : G.Walk (cyc (cPred b)) (cyc (cSucc a)) := B0.symm.p
    let W5 : G.Walk (cyc (cSucc a)) (cyc (cPred jn)) := Bj.p
    let W6 : G.Walk (cyc (cPred jn)) (cyc b) := (cycSegWalk hc b (cPred jn)).reverse
    have hW1p : W1.IsPath := cycSegWalk_isPath hc jn a
    have hW2p : W2.IsPath := B.symm.isPath
    have hW3p : W3.IsPath := E.symm.isPath
    have hW4p : W4.IsPath := B0.symm.isPath
    have hW5p : W5.IsPath := Bj.isPath
    have hW6p : W6.IsPath := (cycSegWalk_isPath hc b (cPred jn)).reverse
    have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_tail_mem_Cmem hc jn a hu
    have hW1empty : jn = a → W1.support.tail = [] := by
      intro hjna
      subst jn
      have hnil : W1 = Walk.nil := by
        rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
        simpa [W1] using cycSegWalk_self hc a
      simp [hnil]
    have hW1tail : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
        jn ≠ a ∧ (pos a jn < pos a t ∨ pos a t ≤ 0) := by
      intro t
      by_cases hjna : jn = a
      · rw [hW1empty hjna]
        constructor
        · intro h
          exact absurd h (by simp)
        · rintro ⟨hne, -⟩
          exact absurd hjna hne
      · have hpos0 : pos a a < pos a jn := by
          rw [pos_self]
          exact hjna_pos hjna
        have h := mem_cycSegWalk_tail_pos_of_gt hc (base := a)
          (u := jn) (v := a) (t := t) hpos0
        have hpa : pos a a = 0 := pos_self a
        rw [hpa] at h
        constructor
        · intro hm
          exact ⟨hjna, h.mp hm⟩
        · rintro ⟨-, hh⟩
          exact h.mpr hh
    have hW3tail_eq : W3.support.tail = [cyc (cPred b)] := by
      simpa [W3] using hErevtail
    have hW3ind : ∀ t : Fin L, cyc t ∈ W3.support.tail ↔ t = cPred b := by
      intro t
      rw [hW3tail_eq]
      constructor
      · intro h
        rw [List.mem_singleton] at h
        exact hcyc h
      · intro h
        rw [List.mem_singleton, h]
    have hW3C : ∀ u ∈ W3.support.tail, Cmem cyc u := by
      intro u hu
      rw [hW3tail_eq] at hu
      rw [List.mem_singleton] at hu
      rw [hu]
      exact hw1C
    have hW6inf : ∀ t : Fin L, cyc t ∈ W6.support.tail ↔
        pos a b ≤ pos a t ∧ pos a t < pos a (cPred jn) := by
      intro t
      exact mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hwj_ge_b
    have hW6C : ∀ u ∈ W6.support.tail, Cmem cyc u :=
      fun u hu => cycSegWalk_reverse_tail_mem_Cmem hc b (cPred jn) hu
    have hmem2 : cyc X ∈ W2.support.tail := by
      refine arc_end_mem_tail B.symm ?_
      intro hEq
      have hp := congrArg (pos a) (hcyc hEq)
      rw [pos_self] at hp
      change 0 = pos a X at hp
      omega
    have hmem3 : cyc (cPred b) ∈ W3.support.tail := by
      rw [hW3tail_eq]
      simp
    have hmem4 : cyc (cSucc a) ∈ W4.support.tail :=
      arc_end_mem_tail B0.symm hw1u1
    have hmem5 : cyc (cPred jn) ∈ W5.support.tail :=
      arc_end_mem_tail Bj huiwj
    have D12 : W1.support.tail.Disjoint W2.support.tail := by
      by_cases hjna : jn = a
      · rw [hW1empty hjna]
        exact List.disjoint_nil_left _
      · apply list_disjoint_symm
        refine arc_tail_disjoint_of_tail_C B.symm hxC hW1C ?_
        intro hm
        have h1 := (hW1tail X).mp hm
        rw [hpx2] at h1
        have hle := hjn_le_b h1.1
        rw [hb4] at hle
        omega
    have D13 : W1.support.tail.Disjoint W3.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW3C ?_
      intro t h1 h3
      by_cases hjna : jn = a
      · rw [hW1empty hjna] at h1
        simp at h1
      · have p1 := (hW1tail t).mp h1
        have p3 := (hW3ind t).mp h3
        rw [p3, hw1p3] at p1
        have hle := hjn_le_b p1.1
        rw [hb4] at hle
        omega
    have D14 : W1.support.tail.Disjoint W4.support.tail := by
      by_cases hjna : jn = a
      · rw [hW1empty hjna]
        exact List.disjoint_nil_left _
      · apply list_disjoint_symm
        refine arc_tail_disjoint_of_tail_C B0.symm hu1C hW1C ?_
        intro hm
        have h1 := (hW1tail (cSucc a)).mp hm
        rw [hu1_pos] at h1
        have hle := hjn_le_b h1.1
        rw [hb4] at hle
        omega
    have D15 : W1.support.tail.Disjoint W5.support.tail := by
      by_cases hjna : jn = a
      · rw [hW1empty hjna]
        exact List.disjoint_nil_left _
      · apply list_disjoint_symm
        refine arc_tail_disjoint_of_tail_C Bj hwjC hW1C ?_
        intro hm
        have h1 := (hW1tail (cPred jn)).mp hm
        have hpj := hjna_pj h1.1
        have hge := hwj_ge_b
        rw [hb4] at hge
        omega
    have D16 : W1.support.tail.Disjoint W6.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW6C ?_
      intro t h1 h6
      by_cases hjna : jn = a
      · rw [hW1empty hjna] at h1
        simp at h1
      · have p1 := (hW1tail t).mp h1
        have p6 := (hW6inf t).mp h6
        rw [hjna_pj p1.1] at p6
        omega
    have D23 : W2.support.tail.Disjoint W3.support.tail := by
      refine arc_tail_disjoint_of_tail_C B.symm hxC hW3C ?_
      intro hm
      have h3 := (hW3ind X).mp hm
      exact hx_w1 (by rw [h3])
    have D24 : W2.support.tail.Disjoint W4.support.tail := by
      refine arc_tail_disjoint_of_no_share_interior B.symm B0.symm hxC hu1C hx_u1 ?_
      intro z hz2 hz2a hz2X hz4 hz4w1 hz4u1
      have hzB : z ∈ B.p.support := by simpa [Arc.symm] using hz2
      have hzB0 : z ∈ B0.p.support := by simpa [Arc.symm] using hz4
      exact false_of_arc_share_interior_of_consec hmax (i := cSucc a) B0 B
        hzB0 hz4u1 hz4w1 hzB hz2X hz2a
    have D25 : W2.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_no_share_interior B.symm Bj hxC hwjC hx_wj ?_
      intro z hz2 hz2a hz2X hz5 hz5u1 hz5wj
      have hzB : z ∈ B.p.support := by simpa [Arc.symm] using hz2
      exact false_of_arc_share_interior_of_consec hmax (i := cSucc a) Bj B
        hz5 hz5u1 hz5wj hzB hz2X hz2a
    have D26 : W2.support.tail.Disjoint W6.support.tail := by
      refine arc_tail_disjoint_of_tail_C B.symm hxC hW6C ?_
      intro hm
      have h6 := (hW6inf X).mp hm
      rw [hpx2, hb4] at h6
      omega
    have D34 : W3.support.tail.Disjoint W4.support.tail := by
      rw [List.disjoint_left]
      intro z hz3 hz4
      have hzw1 : z = cyc (cPred b) := by
        rw [hW3tail_eq] at hz3
        simpa using hz3
      rw [hzw1] at hz4
      exact start_not_mem_tail B0.symm.isPath hz4
    have D35 : W3.support.tail.Disjoint W5.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C Bj hwjC hW3C ?_
      intro hm
      have h3 := (hW3ind (cPred jn)).mp hm
      exact hwj_ne_w1 (by rw [h3])
    have D36 : W3.support.tail.Disjoint W6.support.tail := by
      refine arc_tail_disjoint_of_tail_C E.symm hw1C hW6C ?_
      intro hm
      have h6 := (hW6inf (cPred b)).mp hm
      rw [hw1p3, hb4] at h6
      omega
    have D45 : W4.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_no_share_interior B0.symm Bj hu1C hwjC huiwj ?_
      intro z hz4 hz4w1 hz4u1 hz5 hz5u1 hz5wj
      have hzB0 : z ∈ B0.p.support := by simpa [Arc.symm] using hz4
      have hC2 : Arc G cyc H (cyc (cPred b)) (cyc (cPred jn)) :=
        arc_between_ends_of_share_interior B0 Bj hzB0 hz4u1 hz4w1 hz5 hz5u1 hz5wj
      exact no_arc_WPred_distinct hmax hconn hdisj hjn_ne_b.symm hnext.att_b hnextj.att_b hC2
    have D46 : W4.support.tail.Disjoint W6.support.tail := by
      refine arc_tail_disjoint_of_tail_C B0.symm hu1C hW6C ?_
      intro hm
      have h6 := (hW6inf (cSucc a)).mp hm
      rw [hu1_pos, hb4] at h6
      omega
    have D56 : W5.support.tail.Disjoint W6.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bj hwjC hW6C ?_
      exact start_not_mem_tail hW6p
    let C : Chain V G (cyc jn) (cyc b) :=
      Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
        (Chain.cons W5 (Chain.cons W6 (Chain.nil (G := G) (cyc b)))))))
    have hAll : C.AllPath :=
      ⟨hW1p, hW2p, hW3p, hW4p, hW5p, hW6p, trivial⟩
    have hPair : C.PairTail :=
      chain6_pairTail W1 W2 W3 W4 W5 W6
        D12 D13 D14 D15 D16 D23 D24 D25 D26 D34 D35 D36 D45 D46 D56
    have hsnot : cyc jn ∉ C.tails.flatten := by
      intro hm
      rw [mem_tails6_iff] at hm
      rcases hm with h1 | hrest
      · by_cases hjna : jn = a
        · rw [hW1empty hjna] at h1
          simp at h1
        · have p1 := (hW1tail jn).mp h1
          have hle := hjn_le_b p1.1
          have hpos : 0 < pos a jn := hjna_pos p1.1
          omega
      rcases hrest with h2 | hrest
      · have hEq := arc_Cmem_of_mem_tail B.symm hxC h2 ⟨jn, rfl⟩
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hpx2] at hp
        by_cases hjna : jn = a
        · rw [hjna, pos_self] at hp
          omega
        · have hle := hjn_le_b hjna
          rw [hb4] at hle
          omega
      rcases hrest with h3 | hrest
      · have h3' := (hW3ind jn).mp h3
        have hp := congrArg (pos a) h3'
        rw [hw1p3] at hp
        by_cases hjna : jn = a
        · rw [hjna, pos_self] at hp
          omega
        · have hle := hjn_le_b hjna
          rw [hb4] at hle
          omega
      rcases hrest with h4 | hrest
      · have hEq := arc_Cmem_of_mem_tail B0.symm hu1C h4 ⟨jn, rfl⟩
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hu1_pos] at hp
        by_cases hjna : jn = a
        · rw [hjna, pos_self] at hp
          omega
        · have hle := hjn_le_b hjna
          rw [hb4] at hle
          omega
      rcases hrest with h5 | h6
      · have hEq := arc_Cmem_of_mem_tail Bj hwjC h5 ⟨jn, rfl⟩
        have hp := congrArg (pos a) (hcyc hEq)
        by_cases hjna : jn = a
        · rw [hjna] at hp
          rw [pos_self, pos_cPred_self hL a] at hp
          omega
        · rw [hjna_pj hjna] at hp
          omega
      · have h6' := (hW6inf jn).mp h6
        by_cases hjna : jn = a
        · have hle := h6'.1
          rw [hjna, pos_self, hb4] at hle
          omega
        · rw [hjna_pj hjna] at h6'
          omega
    have hcover : ∀ t : Fin L, cyc t = cyc jn ∨ cyc t ∈ C.tails.flatten := by
      intro t
      by_cases htj : t = jn
      · left
        rw [htj]
      · right
        rw [mem_tails6_iff]
        by_cases htx : t = X
        · rw [htx]
          exact Or.inr (Or.inl hmem2)
        by_cases htw1 : t = cPred b
        · rw [htw1]
          exact Or.inr (Or.inr (Or.inl hmem3))
        by_cases htu : t = cSucc a
        · rw [htu]
          exact Or.inr (Or.inr (Or.inr (Or.inl hmem4)))
        by_cases htwj : t = cPred jn
        · rw [htwj]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem5))))
        have hpt_ne_jn : pos a t ≠ pos a jn := by
          intro hp
          exact htj (pos_injective a hp)
        have hpt_ne_x : pos a t ≠ 2 := by
          intro hp
          exact htx (pos_injective a (by rw [hp, hpx2]))
        have hpt_ne_w1 : pos a t ≠ 3 := by
          intro hp
          exact htw1 (pos_injective a (by rw [hp, hw1p3]))
        have hpt_ne_u1 : pos a t ≠ 1 := by
          intro hp
          exact htu (pos_injective a (by rw [hp, hu1_pos]))
        have hpt_ne_wj : pos a t ≠ pos a (cPred jn) := by
          intro hp
          exact htwj (pos_injective a hp)
        by_cases hpt0 : pos a t = 0
        · have hta : t = a := pos_injective a (by rw [hpt0, pos_self])
          have hjna : jn ≠ a := fun h => htj (hta.trans h.symm)
          refine Or.inl ((hW1tail t).mpr ⟨hjna, ?_⟩)
          rw [hta, pos_self]
          exact Or.inr (le_refl 0)
        · have hpt_ge1 : 1 ≤ pos a t := Nat.one_le_iff_ne_zero.mpr hpt0
          by_cases hlow : pos a t < pos a b
          · have hvals : pos a t = 1 ∨ pos a t = 2 ∨ pos a t = 3 := by
              rw [hb4] at hlow
              omega
            rcases hvals with h | h | h
            · exact absurd h hpt_ne_u1
            · exact absurd h hpt_ne_x
            · exact absurd h hpt_ne_w1
          · have hge_b : pos a b ≤ pos a t := le_of_not_gt hlow
            by_cases hltwj : pos a t < pos a (cPred jn)
            · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
              exact (hW6inf t).mpr ⟨hge_b, hltwj⟩
            · have hge_wj : pos a (cPred jn) ≤ pos a t := le_of_not_gt hltwj
              have hgt_wj : pos a (cPred jn) < pos a t :=
                lt_of_le_of_ne hge_wj (fun h => htwj (pos_injective a h).symm)
              by_cases hjna : jn = a
              · have hwjL := hjn_a_pj hjna
                have hltL := pos_lt a t
                omega
              · have hle := hjn_le_b hjna
                rw [hb4] at hle
                rw [hjna_pj hjna] at hgt_wj
                have hjn_le : pos a jn ≤ pos a t := by omega
                have hjn_lt : pos a jn < pos a t :=
                  lt_of_le_of_ne hjn_le (fun h => htj (pos_injective a h).symm)
                exact Or.inl ((hW1tail t).mpr ⟨hjna, Or.inl hjn_lt⟩)
    have hnoH : ∀ u, u = cyc jn ∨ u ∈ C.tails.flatten → u ∉ H := by
      intro u hu huH
      rcases hu with hu | hu
      · rw [hu] at huH
        exact hdisj (cyc jn) huH jn rfl
      · rw [mem_tails6_iff] at hu
        rcases hu with h1 | hrest
        · apply cycSegWalk_support_not_mem_H hc hdisj jn a u
          · simpa [W1] using List.mem_of_mem_tail h1
          · exact huH
        rcases hrest with h2 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints B.symm
            ⟨a, rfl⟩ ⟨X, rfl⟩ hdisj u
            (List.mem_of_mem_tail h2) huH
        rcases hrest with h3 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints E.symm
            ⟨X, rfl⟩ ⟨cPred b, rfl⟩ hdisj u
            (List.mem_of_mem_tail h3) huH
        rcases hrest with h4 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints B0.symm
            ⟨cPred b, rfl⟩ ⟨cSucc a, rfl⟩ hdisj u
            (List.mem_of_mem_tail h4) huH
        rcases hrest with h5 | h6
        · exact arc_support_not_mem_H_of_cycle_endpoints Bj
            ⟨cSucc a, rfl⟩ ⟨cPred jn, rfl⟩ hdisj u
            (List.mem_of_mem_tail h5) huH
        · apply cycSegWalk_support_not_mem_H hc hdisj b (cPred jn) u
          · simpa [W6] using List.mem_of_mem_tail h6
          · exact huH
    exact false_of_spanning_chain hmax hconn hdisj hnextj.att_b hnext.att_b hjn_ne_b C
      hAll hPair hsnot hcover hnoH

set_option maxHeartbeats 1000000 in
/-- **Bigalke–Jung Lemma 5(8)**: in the case `i = 1 < j` there is no arc
from the half-open segment `C(u_1,w_1]` to `{v_{j+1}, v_1}`. -/
lemma lemma5_8 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b j jn x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnextj : IsNextAtt G cyc H j jn)
    (hja : j ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (Bj : Arc G cyc H (cyc (cSucc a)) (cyc (cPred jn)))
    (B : Arc G cyc H (cyc x) (cyc y))
    (hx : InLeftOpenSeg a b x)
    (hy : y = jn ∨ y = a) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hw1_pos : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hposx_lo : 1 < pos a x := hx.1
  have hposx_lt : pos a x < pos a b := hx.2
  by_cases hpxw1 : pos a x = pos a b - 1
  · have hxw1 : x = cPred b := by
      apply pos_injective a
      rw [hpxw1, hw1_pos]
    have B' : Arc G cyc H (cyc (cPred b)) (cyc y) := by
      rw [← hxw1]
      exact B
    exact lemma5_8_xw1 hmax hconn hdisj hnext hnextj hja Bj B' hy
  · have hpx2 : 2 ≤ pos a x := by omega
    have hpxle : pos a x + 2 ≤ pos a b := by
      have hne : pos a x ≠ pos a b - 1 := hpxw1
      omega
    have hinner : InInner a b x := by
      refine ⟨?_, hpx2, hpxle⟩
      have h1 : 2 ≤ fdist a x := hpx2
      have h2 : fdist a x + 2 ≤ fdist a b := hpxle
      show 4 ≤ fdist a b
      omega
    by_cases hd5 : 5 ≤ pos a b
    · exact lemma5_8_interior_d5 hmax hconn hdisj hnext hnextj hja halpha B0 Bj
        hinner B hy hd5
    · have hb4 : pos a b = 4 := by omega
      have hx2 : pos a x = 2 := by
        have h1 : 2 ≤ pos a x := hinner.2.1
        have h2 : pos a x + 2 ≤ pos a b := hinner.2.2
        rw [hb4] at h2
        omega
      have hpos2 : pos a (cSucc (cSucc a)) = 2 := by
        have hpos1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
        have hsucc : pos a (cSucc (cSucc a)) = pos a (cSucc a) + 1 := by
          apply pos_cSucc_of_lt hL
          rw [hpos1]
          omega
        rw [hsucc, hpos1]
      have hxeq : x = cSucc (cSucc a) :=
        pos_injective a (hx2.trans hpos2.symm)
      have hx' : InInner a b (cSucc (cSucc a)) := by
        rw [← hxeq]
        exact hinner
      have B' : Arc G cyc H (cyc (cSucc (cSucc a))) (cyc y) := by
        rw [← hxeq]
        exact B
      exact lemma5_8_interior4 hmax hconn hdisj hnext hnextj hja halpha B0 Bj
        hx' hb4 B' hy

lemma exists_shell_w1_to_inner_d5_cmem {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {x : Fin L} (hx : InInner a b x) (hd5 : 5 ≤ pos a b) :
    ∃ W : G.Walk (cyc (cPred b)) (cyc x),
      W.IsPath ∧ (∀ z ∈ W.support.tail, Cmem cyc z) ∧
        (∀ t : Fin L, cyc t ∈ W.support.tail ↔
          1 ≤ pos a t ∧ pos a t < pos a (cPred b)) := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hu1_pos : pos a (cSucc a) = 1 := by simpa [pos] using pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 := by
    simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hx2 : 2 ≤ pos a x := hx.2.1
  have hx3 : pos a x + 2 ≤ pos a b := hx.2.2
  have hd4 : 4 ≤ pos a b := by omega
  have hu1x : cSucc a ≠ x := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hu1_pos] at hp
    omega
  have hxu1 : x ≠ cSucc a := hu1x.symm
  have hw1u1 : cPred b ≠ cSucc a := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hw1_pos, hu1_pos] at hp
    omega
  have hw1x : cPred b ≠ x := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hw1_pos] at hp
    omega
  obtain ⟨y, hy_in, hy_ne⟩ :=
    exists_other_inner_of_five_le hmax hconn hdisj hnext hx hd5
  let S : Finset (Fin L) := Finset.univ.filter (fun t => InInner a b t ∧ t ≠ x)
  have hmemS : ∀ t, t ∈ S.toList ↔ InInner a b t ∧ t ≠ x := by
    intro t
    simp [S]
  have hSne : S.Nonempty := by
    refine ⟨y, ?_⟩
    simp [S, hy_in, hy_ne]
  have hSlist_ne : S.toList ≠ [] := Finset.Nonempty.toList_ne_nil hSne
  obtain ⟨s, ts, hSts⟩ := List.exists_cons_of_ne_nil hSlist_ne
  have hs_in : InInner a b s := ((hmemS s).mp (by rw [hSts]; exact List.mem_cons_self)).1
  have hts_in : ∀ t ∈ ts, InInner a b t := by
    intro t ht
    have hm : t ∈ S.toList := by rw [hSts]; exact List.mem_cons_of_mem _ ht
    exact ((hmemS t).mp hm).1
  have hts_ne_x : ∀ t ∈ ts, t ≠ x := by
    intro t ht
    have hm : t ∈ S.toList := by rw [hSts]; exact List.mem_cons_of_mem _ ht
    exact ((hmemS t).mp hm).2
  have hnd_ts : (s :: ts).Nodup := by
    rw [← hSts]
    exact Finset.nodup_toList S
  have hadj0 := adjList_w1_to_inner_to_u1_x hmax hconn hdisj hnext halpha B0
    s hs_in ts x hx hnd_ts hts_in
  have hadj : AdjList G (cyc (cPred b))
      (((S.toList) ++ [cSucc a, x]).map cyc) := by
    rw [hSts]
    exact hadj0
  let pre : List V := (S.toList ++ [cSucc a]).map cyc
  have hadj' : AdjList G (cyc (cPred b)) (pre ++ [cyc x]) := by
    dsimp only [pre]
    have hEq : (S.toList ++ [cSucc a]).map cyc ++ [cyc x] =
        ((S.toList ++ [cSucc a, x]).map cyc) := by
      simp [List.map_append, List.append_assoc]
    rw [hEq]
    exact hadj
  have hnotS_w1 : cPred b ∉ S.toList := by
    intro hm
    have hin := ((hmemS _).mp hm).1
    have hfdw : fdist a (cPred b) = fdist a b - 1 := by simpa [pos] using hw1_pos
    have h1 := hin.2.2
    omega
  have hnotS_u1 : cSucc a ∉ S.toList := by
    intro hm
    have hin := ((hmemS _).mp hm).1
    have hfdu : fdist a (cSucc a) = 1 := by simpa [pos] using hu1_pos
    have h1 := hin.2.1
    omega
  have hnotS_x : x ∉ S.toList := by
    intro hm
    exact ((hmemS x).mp hm).2 rfl
  have hnd_u1x : [cSucc a, x].Nodup := by
    simp [List.nodup_cons, hu1x]
  have hnd_append : (S.toList ++ [cSucc a, x]).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList S, hnd_u1x, ?_⟩
    intro u hu v hv huv
    rcases List.mem_cons.mp hv with hv1 | hvx
    · rw [huv, hv1] at hu
      exact hnotS_u1 hu
    · have hvx' : v = x := by simpa using hvx
      rw [huv, hvx'] at hu
      exact hnotS_x hu
  have hnd_Fin : (cPred b :: (S.toList ++ [cSucc a, x])).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd_append⟩
    intro hm
    rcases List.mem_append.mp hm with hmS | hmux
    · exact hnotS_w1 hmS
    · rcases List.mem_cons.mp hmux with h1 | h2
      · exact hw1u1 h1
      · have hx' : cPred b = x := by simpa using h2
        exact hw1x hx'
  have hndV : (cyc (cPred b) :: (pre ++ [cyc x])).Nodup := by
    have hEq : cyc (cPred b) :: (pre ++ [cyc x]) =
        (cPred b :: (S.toList ++ [cSucc a, x])).map cyc := by
      dsimp only [pre]
      rw [List.map_cons, List.map_append, List.map_append]
      simp
    rw [hEq]
    exact List.Nodup.map hcyc hnd_Fin
  obtain ⟨W, hWpath, hWsup⟩ :=
    exists_path_of_adjList_to_last pre hadj' hndV
  have hWsup' : W.support =
      (cPred b :: (S.toList ++ [cSucc a, x])).map cyc := by
    rw [hWsup]
    dsimp only [pre]
    rw [List.map_cons, List.map_append, List.map_append]
    simp
  have hmem_sup : ∀ t : Fin L, cyc t ∈ W.support ↔
      t = cPred b ∨ (InInner a b t ∧ t ≠ x) ∨ t = cSucc a ∨ t = x := by
    intro t
    rw [hWsup', List.mem_map_of_injective hcyc]
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false, hmemS]
  have hnoH : ∀ z ∈ W.support, z ∉ H := by
    intro z hz hzH
    rw [hWsup'] at hz
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
    exact hdisj (cyc k) hzH k rfl
  have hCmem_tail : ∀ z ∈ W.support.tail, Cmem cyc z := by
    intro z hz
    have hzS : z ∈ W.support := List.mem_of_mem_tail hz
    rw [hWsup'] at hzS
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hzS
    exact ⟨k, rfl⟩
  refine ⟨W, hWpath, hCmem_tail, ?_⟩
  intro t
  constructor
  · intro hm
    rw [mem_tail_iff_of_isPath hWpath] at hm
    obtain ⟨hSup, hne⟩ := hm
    have hcases := (hmem_sup t).mp hSup
    rcases hcases with hA | h23
    · exfalso
      exact hne (congrArg cyc hA)
    rcases h23 with hB | h34
    · have h2 : 2 ≤ pos a t := hB.1.2.1
      have h3 : pos a t + 2 ≤ pos a b := hB.1.2.2
      have hw : pos a (cPred b) = pos a b - 1 := hw1_pos
      omega
    rcases h34 with hC | hD
    · have hpu : pos a t = 1 := by rw [hC, hu1_pos]
      have hw : pos a (cPred b) = pos a b - 1 := hw1_pos
      omega
    · have h2 : 2 ≤ pos a t := by rw [hD]; exact hx2
      have h3 : pos a t + 2 ≤ pos a b := by rw [hD]; exact hx3
      omega
  · intro hpos
    have hp1 : 1 ≤ pos a t := hpos.1
    have hp2 : pos a t < pos a (cPred b) := hpos.2
    have hw : pos a (cPred b) = pos a b - 1 := hw1_pos
    rw [mem_tail_iff_of_isPath hWpath]
    refine ⟨?_, ?_⟩
    · rw [hmem_sup t]
      by_cases hpt : pos a t = 1
      · exact Or.inr (Or.inr (Or.inl (by
          apply pos_injective a
          rw [hpt, hu1_pos])))
      · by_cases htx : t = x
        · exact Or.inr (Or.inr (Or.inr htx))
        · refine Or.inr (Or.inl ⟨?_, htx⟩)
          apply InInner.of_fdist_bounds
          · have hp : fdist a t = pos a t := rfl
            omega
          · have hp : fdist a t = pos a t := rfl
            have hpb : fdist a b = pos a b := rfl
            omega
    · intro ht_w1
      have ht_eq : t = cPred b := hcyc ht_w1
      have hpw : pos a t = pos a (cPred b) := by rw [ht_eq]
      omega




set_option maxHeartbeats 1000000 in
/-- Core of Lemma 5(9): a spanning chain built from the two given arcs and a
`w_1 → x` shell whose tail is positions `2, …, d-2` together with `u_1`. -/
lemma lemma5_9_core {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hi : AttIdx G cyc H i)
    (hia : a ≠ i)
    (Bi : Arc G cyc H (cyc (cSucc i)) (cyc (cPred b)))
    (B : Arc G cyc H (cyc x) (cyc y))
    (hy : y = b ∨ y = i)
    (W3 : G.Walk (cyc (cPred b)) (cyc x))
    (hW3p : W3.IsPath)
    (hW3C : ∀ u ∈ W3.support.tail, Cmem cyc u)
    (hW3tail : ∀ t : Fin L, cyc t ∈ W3.support.tail ↔
      1 ≤ pos a t ∧ pos a t < pos a (cPred b))
    (hxpos : 1 ≤ pos a x ∧ pos a x < pos a (cPred b))
    (hBiB : Bi.p.support.tail.Disjoint B.p.support.tail) : False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd2 : 2 ≤ pos a b := by
    simpa [pos] using hnext.fdist_ge_two hmax hconn hdisj
  have hia' : i ≠ a := Ne.symm hia
  have hq_ge_d : pos a b ≤ pos a i := by
    have := hnext.min hi hia'
    simpa [pos] using this
  have hsi := att_succ_pos_of_next hmax hconn hdisj hnext hi hia'
  have hui_pos : pos a (cSucc i) = pos a i + 1 := hsi.1
  have hui_le : pos a (cSucc i) ≤ L - 1 := hsi.2
  have hu1_pos : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hw1_pos : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hui_ne_w1 : cyc (cSucc i) ≠ cyc (cPred b) := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hui_pos, hw1_pos] at hp
    omega
  have hx_ne_b : cyc x ≠ cyc b := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    have hxlt := hxpos.2
    rw [hw1_pos] at hxlt
    omega
  have hx_ne_i : cyc x ≠ cyc i := by
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    have hxlt := hxpos.2
    rw [hw1_pos] at hxlt
    omega
  have hw1C : Cmem cyc (cyc (cPred b)) := ⟨cPred b, rfl⟩
  have huiC : Cmem cyc (cyc (cSucc i)) := ⟨cSucc i, rfl⟩
  have haC : Cmem cyc (cyc a) := ⟨a, rfl⟩
  have hbC : Cmem cyc (cyc b) := ⟨b, rfl⟩
  have hiC : Cmem cyc (cyc i) := ⟨i, rfl⟩
  have hxC : Cmem cyc (cyc x) := ⟨x, rfl⟩
  have hgt_a_ui : pos a a < pos a (cSucc i) := by
    rw [pos_self]
    rw [hui_pos]
    omega
  rcases hy with hy | hy
  · subst y
    -- `y = b`, chain from `a` to `i`
    let W1 : G.Walk (cyc a) (cyc (cSucc i)) :=
      (cycSegWalk hc (cSucc i) a).reverse
    let W2 : G.Walk (cyc (cSucc i)) (cyc (cPred b)) := Bi.p
    let W4 : G.Walk (cyc x) (cyc b) := B.p
    let W5 : G.Walk (cyc b) (cyc i) := cycSegWalk hc b i
    have hW1p : W1.IsPath := (cycSegWalk_isPath hc (cSucc i) a).reverse
    have hW2p : W2.IsPath := Bi.isPath
    have hW4p : W4.IsPath := B.isPath
    have hW5p : W5.IsPath := cycSegWalk_isPath hc b i
    have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_reverse_tail_mem_Cmem hc (cSucc i) a hu
    have hW5C : ∀ u ∈ W5.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_tail_mem_Cmem hc b i hu
    have hW1inf : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
        pos a (cSucc i) ≤ pos a t := by
      intro t
      have h := mem_cycSegWalk_reverse_tail_pos_of_gt hc (base := a)
        (u := cSucc i) (v := a) (t := t) hgt_a_ui
      constructor
      · intro hm
        rcases h.mp hm with hle | hlt
        · exact hle
        · rw [pos_self] at hlt
          omega
      · intro hle
        exact h.mpr (Or.inl hle)
    have hW5inf : ∀ t : Fin L, cyc t ∈ W5.support.tail ↔
        pos a b < pos a t ∧ pos a t ≤ pos a i := by
      intro t
      exact mem_cycSegWalk_tail_pos_of_le hc (base := a) (u := b) (v := i)
        (t := t) hq_ge_d
    have hmem2 : cyc (cPred b) ∈ W2.support.tail :=
      arc_end_mem_tail Bi hui_ne_w1
    have hmem4 : cyc b ∈ W4.support.tail :=
      arc_end_mem_tail B hx_ne_b
    have hw1_not_W1 : cyc (cPred b) ∉ W1.support.tail := by
      intro hm
      have hp := (hW1inf (cPred b)).mp hm
      rw [hui_pos, hw1_pos] at hp
      omega
    have hw1_not_W3 : cyc (cPred b) ∉ W3.support.tail := by
      intro hm
      have hp := (hW3tail (cPred b)).mp hm
      omega
    have hw1_not_W5 : cyc (cPred b) ∉ W5.support.tail := by
      intro hm
      have hp := (hW5inf (cPred b)).mp hm
      rw [hw1_pos] at hp
      omega
    have hb_not_W1 : cyc b ∉ W1.support.tail := by
      intro hm
      have hp := (hW1inf b).mp hm
      rw [hui_pos] at hp
      omega
    have hb_not_W3 : cyc b ∉ W3.support.tail := by
      intro hm
      have hp := (hW3tail b).mp hm
      rw [hw1_pos] at hp
      omega
    have hb_not_W5 : cyc b ∉ W5.support.tail := by
      intro hm
      have hp := (hW5inf b).mp hm
      omega
    have D12 : W1.support.tail.Disjoint W2.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C Bi hw1C hW1C ?_
      exact hw1_not_W1
    have D13 : W1.support.tail.Disjoint W3.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW3C ?_
      intro t h1 h3
      have p1 := (hW1inf t).mp h1
      have p3 := (hW3tail t).mp h3
      rw [hui_pos] at p1
      rw [hw1_pos] at p3
      omega
    have D14 : W1.support.tail.Disjoint W4.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C B hbC hW1C ?_
      exact hb_not_W1
    have D15 : W1.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW5C ?_
      intro t h1 h5
      have p1 := (hW1inf t).mp h1
      have p5 := (hW5inf t).mp h5
      rw [hui_pos] at p1
      omega
    have D23 : W2.support.tail.Disjoint W3.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bi hw1C hW3C ?_
      exact hw1_not_W3
    have D24 : W2.support.tail.Disjoint W4.support.tail := by
      have hne24 : cyc (cPred b) ≠ cyc b := by
        intro hEq
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hw1_pos] at hp
        omega
      refine arc_tail_disjoint_of_no_share_interior Bi B hw1C hbC hne24 ?_
      intro z hz1 hz1x hz1y hz2 hz2x hz2y
      have hx1_ne : cyc (cSucc i) ≠ cyc (cSucc (cPred b)) := by
        rw [cSucc_cPred]
        intro hEq
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hui_pos] at hp
        omega
      have hx2_ne : cyc x ≠ cyc (cPred b) := by
        intro hEq
        have hp := congrArg (pos a) (hcyc hEq)
        have hxlt := hxpos.2
        omega
      have hconsec : ∀ {u : V} (B2 : Arc G cyc H (cyc x) u),
          u = cyc (cSucc (cPred b)) → z ∈ B2.p.support → z ≠ cyc x → z ≠ u →
          False := by
        intro u B2 hu hz2u hz2x' hz2u'
        subst hu
        exact shared_interior_false_of_consec_ends hmax Bi B2 hx1_ne hx2_ne
          hz1 hz1x hz1y hz2u hz2x' hz2u'
      exact hconsec B (by rw [cSucc_cPred]) hz2 hz2x hz2y
    have D25 : W2.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bi hw1C hW5C ?_
      exact hw1_not_W5
    have D34 : W3.support.tail.Disjoint W4.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C B hbC hW3C ?_
      exact hb_not_W3
    have D35 : W3.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW3C hW5C ?_
      intro t h3 h5
      have p3 := (hW3tail t).mp h3
      have p5 := (hW5inf t).mp h5
      rw [hw1_pos] at p3
      omega
    have D45 : W4.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C B hbC hW5C ?_
      exact hb_not_W5
    let C : Chain V G (cyc a) (cyc i) :=
      Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
        (Chain.cons W5 (Chain.nil (G := G) (cyc i))))))
    have hAll : C.AllPath :=
      ⟨hW1p, hW2p, hW3p, hW4p, hW5p, trivial⟩
    have hPair : C.PairTail :=
      chain5_pairTail W1 W2 W3 W4 W5
        D12 D13 D14 D15 D23 D24 D25 D34 D35 D45
    have hsnot : cyc a ∉ C.tails.flatten := by
      intro hm
      rw [mem_tails5_iff] at hm
      rcases hm with h1 | hrest
      · have hp := (hW1inf a).mp h1
        rw [pos_self] at hp
        omega
      rcases hrest with h2 | hrest
      · have hEq := arc_Cmem_of_mem_tail Bi hw1C h2 haC
        have hp := congrArg (pos a) (hcyc hEq)
        rw [pos_self, hw1_pos] at hp
        omega
      rcases hrest with h3 | hrest
      · have hp := (hW3tail a).mp h3
        rw [pos_self] at hp
        omega
      rcases hrest with h4 | h5
      · have hEq := arc_Cmem_of_mem_tail B hbC h4 haC
        have hp := congrArg (pos a) (hcyc hEq)
        rw [pos_self] at hp
        omega
      · have hp := (hW5inf a).mp h5
        rw [pos_self] at hp
        omega
    have hcover : ∀ t : Fin L, cyc t = cyc a ∨ cyc t ∈ C.tails.flatten := by
      intro t
      by_cases hta : t = a
      · left
        rw [hta]
      · right
        rw [mem_tails5_iff]
        have hpt_ne0 : pos a t ≠ 0 := by
          intro h0
          apply hta
          apply pos_injective a
          rw [h0, pos_self]
        have hpt_ge1 : 1 ≤ pos a t := Nat.one_le_iff_ne_zero.mpr hpt_ne0
        by_cases hltw : pos a t < pos a (cPred b)
        · refine Or.inr (Or.inr (Or.inl ?_))
          exact (hW3tail t).mpr ⟨hpt_ge1, hltw⟩
        · have hgew := le_of_not_gt hltw
          by_cases heqw : pos a t = pos a (cPred b)
          · have ht_eq : t = cPred b := pos_injective a heqw
            rw [ht_eq]
            exact Or.inr (Or.inl hmem2)
          · have hgtw : pos a (cPred b) < pos a t :=
              lt_of_le_of_ne hgew (Ne.symm heqw)
            have hge_d : pos a b ≤ pos a t := by
              rw [hw1_pos] at hgtw
              omega
            by_cases heqb : pos a t = pos a b
            · have ht_eq : t = b := pos_injective a heqb
              rw [ht_eq]
              exact Or.inr (Or.inr (Or.inr (Or.inl hmem4)))
            · have hgt_d : pos a b < pos a t :=
                lt_of_le_of_ne hge_d (Ne.symm heqb)
              by_cases hle_i : pos a t ≤ pos a i
              · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
                exact (hW5inf t).mpr ⟨hgt_d, hle_i⟩
              · have hgt_i : pos a i < pos a t := lt_of_not_ge hle_i
                refine Or.inl ?_
                exact (hW1inf t).mpr (by rw [hui_pos]; omega)
    have hnoH : ∀ u, u = cyc a ∨ u ∈ C.tails.flatten → u ∉ H := by
      intro u hu huH
      rcases hu with rfl | hu
      · exact hdisj (cyc a) huH a rfl
      · rw [mem_tails5_iff] at hu
        rcases hu with h1 | hrest
        · apply cycSegWalk_support_not_mem_H hc hdisj (cSucc i) a u
          · simpa [W1] using List.mem_of_mem_tail h1
          · exact huH
        rcases hrest with h2 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints Bi huiC hw1C hdisj u
            (List.mem_of_mem_tail h2) huH
        rcases hrest with h3 | hrest
        · obtain ⟨k, hk⟩ := hW3C u h3
          exact hdisj u huH k hk.symm
        rcases hrest with h4 | h5
        · exact arc_support_not_mem_H_of_cycle_endpoints B hxC hbC hdisj u
            (List.mem_of_mem_tail h4) huH
        · apply cycSegWalk_support_not_mem_H hc hdisj b i u
          · simpa [W5] using List.mem_of_mem_tail h5
          · exact huH
    exact false_of_spanning_chain hmax hconn hdisj hnext.att_a hi hia C
      hAll hPair hsnot hcover hnoH
  · subst y
    -- `y = i`, chain from `a` to `b`
    let W1 : G.Walk (cyc a) (cyc (cSucc i)) :=
      (cycSegWalk hc (cSucc i) a).reverse
    let W2 : G.Walk (cyc (cSucc i)) (cyc (cPred b)) := Bi.p
    let W4 : G.Walk (cyc x) (cyc i) := B.p
    let W5 : G.Walk (cyc i) (cyc b) := (cycSegWalk hc b i).reverse
    have hW1p : W1.IsPath := (cycSegWalk_isPath hc (cSucc i) a).reverse
    have hW2p : W2.IsPath := Bi.isPath
    have hW4p : W4.IsPath := B.isPath
    have hW5p : W5.IsPath := (cycSegWalk_isPath hc b i).reverse
    have hW1C : ∀ u ∈ W1.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_reverse_tail_mem_Cmem hc (cSucc i) a hu
    have hW5C : ∀ u ∈ W5.support.tail, Cmem cyc u := by
      intro u hu
      exact cycSegWalk_reverse_tail_mem_Cmem hc b i hu
    have hW1inf : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔
        pos a (cSucc i) ≤ pos a t := by
      intro t
      have h := mem_cycSegWalk_reverse_tail_pos_of_gt hc (base := a)
        (u := cSucc i) (v := a) (t := t) hgt_a_ui
      constructor
      · intro hm
        rcases h.mp hm with hle | hlt
        · exact hle
        · rw [pos_self] at hlt
          omega
      · intro hle
        exact h.mpr (Or.inl hle)
    have hW5inf : ∀ t : Fin L, cyc t ∈ W5.support.tail ↔
        pos a b ≤ pos a t ∧ pos a t < pos a i := by
      intro t
      exact mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) (u := b) (v := i)
        (t := t) hq_ge_d
    have hmem2 : cyc (cPred b) ∈ W2.support.tail :=
      arc_end_mem_tail Bi hui_ne_w1
    have hmem4 : cyc i ∈ W4.support.tail :=
      arc_end_mem_tail B hx_ne_i
    have hw1_not_W1 : cyc (cPred b) ∉ W1.support.tail := by
      intro hm
      have hp := (hW1inf (cPred b)).mp hm
      rw [hui_pos, hw1_pos] at hp
      omega
    have hw1_not_W3 : cyc (cPred b) ∉ W3.support.tail := by
      intro hm
      have hp := (hW3tail (cPred b)).mp hm
      omega
    have hw1_not_W5 : cyc (cPred b) ∉ W5.support.tail := by
      intro hm
      have hp := (hW5inf (cPred b)).mp hm
      rw [hw1_pos] at hp
      omega
    have hi_not_W1 : cyc i ∉ W1.support.tail := by
      intro hm
      have hp := (hW1inf i).mp hm
      rw [hui_pos] at hp
      omega
    have hi_not_W3 : cyc i ∉ W3.support.tail := by
      intro hm
      have hp := (hW3tail i).mp hm
      rw [hw1_pos] at hp
      omega
    have hi_not_W5 : cyc i ∉ W5.support.tail := by
      intro hm
      have hp := (hW5inf i).mp hm
      omega
    have D12 : W1.support.tail.Disjoint W2.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C Bi hw1C hW1C ?_
      exact hw1_not_W1
    have D13 : W1.support.tail.Disjoint W3.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW3C ?_
      intro t h1 h3
      have p1 := (hW1inf t).mp h1
      have p3 := (hW3tail t).mp h3
      rw [hui_pos] at p1
      rw [hw1_pos] at p3
      omega
    have D14 : W1.support.tail.Disjoint W4.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C B hiC hW1C ?_
      exact hi_not_W1
    have D15 : W1.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW1C hW5C ?_
      intro t h1 h5
      have p1 := (hW1inf t).mp h1
      have p5 := (hW5inf t).mp h5
      rw [hui_pos] at p1
      omega
    have D23 : W2.support.tail.Disjoint W3.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bi hw1C hW3C ?_
      exact hw1_not_W3
    have D24 : W2.support.tail.Disjoint W4.support.tail := by
      have hne24 : cyc (cPred b) ≠ cyc i := by
        intro hEq
        have hp := congrArg (pos a) (hcyc hEq)
        rw [hw1_pos] at hp
        omega
      refine arc_tail_disjoint_of_no_share_interior Bi B hw1C hiC hne24 ?_
      intro z hz1 hz1x hz1y hz2 hz2x hz2y
      have hz2s : z ∈ B.symm.p.support := by
        simpa [Arc.symm] using hz2
      exact shared_interior_false_of_consec_starts hmax B.symm Bi
        hz2s hz2y hz2x hz1 hz1x hz1y
    have D25 : W2.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C Bi hw1C hW5C ?_
      exact hw1_not_W5
    have D34 : W3.support.tail.Disjoint W4.support.tail := by
      apply list_disjoint_symm
      refine arc_tail_disjoint_of_tail_C B hiC hW3C ?_
      exact hi_not_W3
    have D35 : W3.support.tail.Disjoint W5.support.tail := by
      refine cycle_walk_tails_disjoint_of hW3C hW5C ?_
      intro t h3 h5
      have p3 := (hW3tail t).mp h3
      have p5 := (hW5inf t).mp h5
      rw [hw1_pos] at p3
      omega
    have D45 : W4.support.tail.Disjoint W5.support.tail := by
      refine arc_tail_disjoint_of_tail_C B hiC hW5C ?_
      exact hi_not_W5
    let C : Chain V G (cyc a) (cyc b) :=
      Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
        (Chain.cons W5 (Chain.nil (G := G) (cyc b))))))
    have hAll : C.AllPath :=
      ⟨hW1p, hW2p, hW3p, hW4p, hW5p, trivial⟩
    have hPair : C.PairTail :=
      chain5_pairTail W1 W2 W3 W4 W5
        D12 D13 D14 D15 D23 D24 D25 D34 D35 D45
    have hsnot : cyc a ∉ C.tails.flatten := by
      intro hm
      rw [mem_tails5_iff] at hm
      rcases hm with h1 | hrest
      · have hp := (hW1inf a).mp h1
        rw [pos_self] at hp
        omega
      rcases hrest with h2 | hrest
      · have hEq := arc_Cmem_of_mem_tail Bi hw1C h2 haC
        have hp := congrArg (pos a) (hcyc hEq)
        rw [pos_self, hw1_pos] at hp
        omega
      rcases hrest with h3 | hrest
      · have hp := (hW3tail a).mp h3
        rw [pos_self] at hp
        omega
      rcases hrest with h4 | h5
      · have hEq := arc_Cmem_of_mem_tail B hiC h4 haC
        have hp := congrArg (pos a) (hcyc hEq)
        rw [pos_self] at hp
        omega
      · have hp := (hW5inf a).mp h5
        rw [pos_self] at hp
        omega
    have hcover : ∀ t : Fin L, cyc t = cyc a ∨ cyc t ∈ C.tails.flatten := by
      intro t
      by_cases hta : t = a
      · left
        rw [hta]
      · right
        rw [mem_tails5_iff]
        have hpt_ne0 : pos a t ≠ 0 := by
          intro h0
          apply hta
          apply pos_injective a
          rw [h0, pos_self]
        have hpt_ge1 : 1 ≤ pos a t := Nat.one_le_iff_ne_zero.mpr hpt_ne0
        by_cases hltw : pos a t < pos a (cPred b)
        · refine Or.inr (Or.inr (Or.inl ?_))
          exact (hW3tail t).mpr ⟨hpt_ge1, hltw⟩
        · have hgew := le_of_not_gt hltw
          by_cases heqw : pos a t = pos a (cPred b)
          · have ht_eq : t = cPred b := pos_injective a heqw
            rw [ht_eq]
            exact Or.inr (Or.inl hmem2)
          · have hgtw : pos a (cPred b) < pos a t :=
              lt_of_le_of_ne hgew (Ne.symm heqw)
            have hge_d : pos a b ≤ pos a t := by
              rw [hw1_pos] at hgtw
              omega
            by_cases hlt_i : pos a t < pos a i
            · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
              exact (hW5inf t).mpr ⟨hge_d, hlt_i⟩
            · have hge_i := le_of_not_gt hlt_i
              by_cases heq_i : pos a t = pos a i
              · have ht_eq : t = i := pos_injective a heq_i
                rw [ht_eq]
                exact Or.inr (Or.inr (Or.inr (Or.inl hmem4)))
              · have hgt_i : pos a i < pos a t :=
                  lt_of_le_of_ne hge_i (Ne.symm heq_i)
                refine Or.inl ?_
                exact (hW1inf t).mpr (by rw [hui_pos]; omega)
    have hnoH : ∀ u, u = cyc a ∨ u ∈ C.tails.flatten → u ∉ H := by
      intro u hu huH
      rcases hu with rfl | hu
      · exact hdisj (cyc a) huH a rfl
      · rw [mem_tails5_iff] at hu
        rcases hu with h1 | hrest
        · apply cycSegWalk_support_not_mem_H hc hdisj (cSucc i) a u
          · simpa [W1] using List.mem_of_mem_tail h1
          · exact huH
        rcases hrest with h2 | hrest
        · exact arc_support_not_mem_H_of_cycle_endpoints Bi huiC hw1C hdisj u
            (List.mem_of_mem_tail h2) huH
        rcases hrest with h3 | hrest
        · obtain ⟨k, hk⟩ := hW3C u h3
          exact hdisj u huH k hk.symm
        rcases hrest with h4 | h5
        · exact arc_support_not_mem_H_of_cycle_endpoints B hxC hiC hdisj u
            (List.mem_of_mem_tail h4) huH
        · apply cycSegWalk_support_not_mem_H hc hdisj b i u
          · simpa [W5] using List.mem_of_mem_tail h5
          · exact huH
    exact false_of_spanning_chain hmax hconn hdisj hnext.att_a hnext.att_b hnext.ne C
      hAll hPair hsnot hcover hnoH


end ProofGen.Conjecture199.BJCompLemma5
