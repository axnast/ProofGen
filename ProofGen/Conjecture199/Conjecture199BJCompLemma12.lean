import ProofGen.Conjecture199.Conjecture199BJCompLemma14
import ProofGen.Conjecture199.Conjecture199BJCompLemma10
import ProofGen.Conjecture199.Conjecture199BJCompAttach
import ProofGen.Conjecture199.Conjecture199BJCompAlphaKit

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Lemma 12 (component form)

Path-surgery helpers toward a component-level formalization of Bigalke–Jung
(1979) Lemma 12 (the main Lemma 12 theorem is not yet in this module).

This module contains the reusable list/walk infrastructure for the paper's
path-replacement argument: membership in `drop` via `idxOf`
(`mem_drop_iff_idxOf_ge`), supports of `takeUntil`/`dropUntil` as list
`take`/`drop` (`support_takeUntil_eq_take`, `support_dropUntil_eq_drop`),
replacement of an edge of a simple path by a detour path
(`path_replace_adj_edge`), the vertices of a forward cycle segment by index
(`cycSegWalk_getVert`), membership of cycle edges in forward/reversed segments
(`sym2_cyc_edge_mem_cycSegWalk_of_lt`, `sym2_cyc_edge_mem_cycSegWalk_reverse_of_lt`),
and adjacency of edge endpoints in a simple path's support list
(`idx_eq_succ_or_of_edge_mem`).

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

namespace ProofGen.Conjecture199.BJCompLemma12

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma4_6
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJCompLemma10
open ProofGen.Conjecture199.BJCompAttach
open ProofGen.Conjecture199.BJCompAlphaKit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## General list and path-replacement helpers -/

/-- A vertex of a list occurs at or after position `n` in its `drop n` iff its
first index is at least `n` (for a nodup list). -/
lemma mem_drop_iff_idxOf_ge {α : Type*} [DecidableEq α] {l : List α} {a : α}
    {n : ℕ} (hnd : l.Nodup) (ha : a ∈ l) :
    a ∈ l.drop n ↔ n ≤ l.idxOf a := by
  constructor
  · intro hdrop
    rw [List.mem_iff_getElem] at hdrop
    obtain ⟨k, hk, hget⟩ := hdrop
    have hk' : n + k < l.length := by
      rw [List.length_drop] at hk
      omega
    have hget' : l[n + k] = a := by
      have := List.getElem_drop (xs := l) (i := n) (j := k) (h := by simpa using hk)
      simpa using this.symm.trans hget
    have hidx : l.idxOf a = n + k := by
      have h1 := List.getElem_idxOf (xs := l) (x := a) (List.idxOf_lt_length_iff.mpr ha)
      have h2 : l[l.idxOf a]'(List.idxOf_lt_length_iff.mpr ha) = l[n + k]'hk' := by
        rw [h1, hget']
      exact (List.Nodup.getElem_inj_iff hnd).mp h2
    omega
  · intro hge
    have hlt : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
    rw [List.mem_iff_getElem]
    refine ⟨l.idxOf a - n, ?_, ?_⟩
    · rw [List.length_drop]
      omega
    · have hsub : n + (l.idxOf a - n) = l.idxOf a := by omega
      rw [List.getElem_drop (xs := l) (i := n) (j := l.idxOf a - n)
        (h := by rw [List.length_drop]; omega)]
      simp only [hsub]
      exact List.getElem_idxOf (xs := l) (x := a) (List.idxOf_lt_length_iff.mpr ha)

/-- Support of a `takeUntil` is the corresponding initial segment of the
original support list. -/
lemma support_takeUntil_eq_take {G : SimpleGraph V} {u v s : V}
    {p : G.Walk u v} (hs : s ∈ p.support) :
    (p.takeUntil s hs).support = p.support.take (p.support.idxOf s + 1) := by
  rw [Walk.takeUntil_eq_take, Walk.support_copy, Walk.support_take]

/-- Support of a `dropUntil` is the corresponding final segment of the
original support list. -/
lemma support_dropUntil_eq_drop {G : SimpleGraph V} {u v s : V}
    {p : G.Walk u v} (hs : s ∈ p.support) :
    (p.dropUntil s hs).support = p.support.drop (p.support.idxOf s) := by
  rw [Walk.dropUntil_eq_drop, Walk.support_copy, Walk.drop_support_eq_support_drop_min]
  have hle : p.support.idxOf s ≤ p.length := by
    have hlt := List.idxOf_lt_length_iff.mpr hs
    rw [Walk.length_support] at hlt
    omega
  rw [Nat.min_eq_left hle]

/-- Replacing one edge of a simple path by a detour with the same endpoints and
whose interior avoids the original path gives a simple path. -/
lemma path_replace_adj_edge {G : SimpleGraph V} {s t u v : V}
    (P : G.Walk s t) (hP : P.IsPath)
    (hu : u ∈ P.support) (hv : v ∈ P.support)
    (hidx : P.support.idxOf v = P.support.idxOf u + 1)
    (Q : G.Walk u v) (hQ : Q.IsPath)
    (hQdisj : ∀ z ∈ Q.support, z ≠ u → z ≠ v → z ∉ P.support) :
    ∃ P' : G.Walk s t,
      P'.IsPath ∧
      (∀ z ∈ P.support, z ∈ P'.support) ∧
      (∀ z ∈ Q.support, z ∈ P'.support) ∧
      (∀ z ∈ P'.support, z ∈ P.support ∨ z ∈ Q.support) := by
  classical
  let Pre : G.Walk s u := P.takeUntil u hu
  let Suf : G.Walk v t := P.dropUntil v hv
  have hPrePath : Pre.IsPath := hP.takeUntil hu
  have hSufPath : Suf.IsPath := hP.dropUntil hv
  have hPreSup : Pre.support = P.support.take (P.support.idxOf u + 1) :=
    support_takeUntil_eq_take hu
  have hSufSup : Suf.support = P.support.drop (P.support.idxOf v) :=
    support_dropUntil_eq_drop hv
  have hPnd : P.support.Nodup := hP.support_nodup
  have hQnd : Q.support.Nodup := hQ.support_nodup
  have hPreIdx : ∀ z, z ∈ Pre.support ↔
      z ∈ P.support ∧ P.support.idxOf z < P.support.idxOf u + 1 := by
    intro z
    rw [hPreSup]
    constructor
    · intro hz
      have hzP := List.mem_of_mem_take hz
      rw [List.mem_take_iff_idxOf_lt hzP] at hz
      exact ⟨hzP, hz⟩
    · rintro ⟨hzP, hlt⟩
      exact (List.mem_take_iff_idxOf_lt hzP).mpr hlt
  have hSufIdx : ∀ z, z ∈ Suf.support ↔
      z ∈ P.support ∧ P.support.idxOf v ≤ P.support.idxOf z := by
    intro z
    rw [hSufSup]
    constructor
    · intro hz
      have hzD := List.mem_of_mem_drop hz
      exact ⟨hzD, (mem_drop_iff_idxOf_ge hPnd hzD).mp hz⟩
    · rintro ⟨hzP, hle⟩
      exact (mem_drop_iff_idxOf_ge hPnd hzP).mpr hle
  have hstartUX : P.support.idxOf s = 0 := by
    rw [List.idxOf_eq_zero_iff_head_eq (Walk.support_ne_nil P)]
    exact P.head_support
  -- The replacement only meets `Pre` in its endpoints, and `v` is just past `Pre`.
  have hPreQ : Pre.support.tail.Disjoint Q.support.tail := by
    rw [List.disjoint_left]
    intro z hzPre hzQ
    have hzPre' : z ∈ Pre.support := List.mem_of_mem_tail hzPre
    have hzQ' : z ∈ Q.support := List.mem_of_mem_tail hzQ
    obtain ⟨hzP, hzlt⟩ := (hPreIdx z).mp hzPre'
    have hzu : z ≠ u := by
      intro hEq
      subst z
      exact start_not_mem_tail hQ hzQ
    have hzv : z ≠ v := by
      intro hEq
      subst z
      omega
    exact (hQdisj z hzQ' hzu hzv) hzP
  have hQSuf : Q.support.tail.Disjoint Suf.support.tail := by
    rw [List.disjoint_left]
    intro z hzQ hzS
    have hzQ' : z ∈ Q.support := List.mem_of_mem_tail hzQ
    have hzS' : z ∈ Suf.support := List.mem_of_mem_tail hzS
    obtain ⟨hzP, hge⟩ := (hSufIdx z).mp hzS'
    have hzv : z ≠ v := by
      intro hEq
      subst z
      exact start_not_mem_tail hSufPath hzS
    have hzu : z ≠ u := by
      intro hEq
      subst z
      omega
    exact (hQdisj z hzQ' hzu hzv) hzP
  have hPreSuf : Pre.support.tail.Disjoint Suf.support.tail := by
    rw [List.disjoint_left]
    intro z hzPre hzS
    have hzPre' : z ∈ Pre.support := List.mem_of_mem_tail hzPre
    have hzS' : z ∈ Suf.support := List.mem_of_mem_tail hzS
    obtain ⟨-, hlt⟩ := (hPreIdx z).mp hzPre'
    obtain ⟨-, hge⟩ := (hSufIdx z).mp hzS'
    omega
  have hstartQ : s ∉ Q.support.tail := by
    intro hsQ
    have hsQ' : s ∈ Q.support := List.mem_of_mem_tail hsQ
    have hsu : s ≠ u := by
      intro hEq
      subst s
      exact start_not_mem_tail hQ hsQ
    have hsv : s ≠ v := by
      intro hEq
      subst s
      omega
    exact (hQdisj s hsQ' hsu hsv) (Walk.start_mem_support P)
  have hstartSuf : s ∉ Suf.support.tail := by
    intro hsS
    have hsS' : s ∈ Suf.support := List.mem_of_mem_tail hsS
    obtain ⟨-, hge⟩ := (hSufIdx s).mp hsS'
    omega
  have hPreQPath : (Pre.append Q).IsPath :=
    isPath_append_of_tail_disjoint hPrePath hQ hstartQ hPreQ
  have hJoinSuf : (Pre.append Q).support.tail.Disjoint Suf.support.tail := by
    rw [support_tail_append_walk]
    rw [List.disjoint_append_left]
    exact ⟨hPreSuf, hQSuf⟩
  let P' : G.Walk s t := (Pre.append Q).append Suf
  have hP'Path : P'.IsPath :=
    isPath_append_of_tail_disjoint hPreQPath hSufPath hstartSuf hJoinSuf
  refine ⟨P', hP'Path, ?_, ?_, ?_⟩
  -- (support-inclusion proofs follow)
  · intro z hzP
    have hzidx : z ∈ P.support := hzP
    by_cases hlt : P.support.idxOf z < P.support.idxOf u + 1
    · have hzPre : z ∈ Pre.support := (hPreIdx z).mpr ⟨hzP, hlt⟩
      have hzPreQ : z ∈ (Pre.append Q).support := by
        rw [Walk.support_append]
        exact List.mem_append.mpr (Or.inl hzPre)
      dsimp only [P']
      rw [Walk.support_append]
      exact List.mem_append.mpr (Or.inl hzPreQ)
    · have hge : P.support.idxOf v ≤ P.support.idxOf z := by
        have : P.support.idxOf u + 1 ≤ P.support.idxOf z := by omega
        omega
      by_cases hzv : z = v
      · subst z
        have hvu : v ≠ u := by
          intro hEq
          rw [hEq] at hidx
          omega
        have hvQ : v ∈ Q.support := Walk.end_mem_support Q
        have hvQtail : v ∈ Q.support.tail := by
          have hcons := Walk.cons_tail_support Q
          have hv' : v ∈ (u :: Q.support.tail) := by
            rw [hcons]
            exact hvQ
          simp only [List.mem_cons] at hv'
          exact hv'.resolve_left hvu
        have hvPreQ : v ∈ (Pre.append Q).support := by
          rw [Walk.support_append]
          exact List.mem_append.mpr (Or.inr hvQtail)
        dsimp only [P']
        rw [Walk.support_append]
        exact List.mem_append.mpr (Or.inl hvPreQ)
      · have hzSuf : z ∈ Suf.support := (hSufIdx z).mpr ⟨hzP, hge⟩
        have hzSufTail : z ∈ Suf.support.tail := by
          have hcons := Walk.cons_tail_support Suf
          have hz' : z ∈ (v :: Suf.support.tail) := by
            rw [hcons]
            exact hzSuf
          simp only [List.mem_cons] at hz'
          exact hz'.resolve_left hzv
        dsimp only [P']
        rw [Walk.support_append]
        exact List.mem_append.mpr (Or.inr hzSufTail)
  · intro z hzQ
    by_cases hzu : z = u
    · subst z
      have huPre : u ∈ Pre.support := Walk.end_mem_support Pre
      have huPreQ : u ∈ (Pre.append Q).support := by
        rw [Walk.support_append]
        exact List.mem_append.mpr (Or.inl huPre)
      dsimp only [P']
      rw [Walk.support_append]
      exact List.mem_append.mpr (Or.inl huPreQ)
    · have hzQtail : z ∈ Q.support.tail := by
        have hcons := Walk.cons_tail_support Q
        have hz' : z ∈ (u :: Q.support.tail) := by
          rw [hcons]
          exact hzQ
        simp only [List.mem_cons] at hz'
        exact hz'.resolve_left hzu
      have hzPreQ : z ∈ (Pre.append Q).support := by
        rw [Walk.support_append]
        exact List.mem_append.mpr (Or.inr hzQtail)
      dsimp only [P']
      rw [Walk.support_append]
      exact List.mem_append.mpr (Or.inl hzPreQ)
  · intro z hz
    dsimp only [P'] at hz
    rw [Walk.support_append, Walk.support_append, List.mem_append,
      List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · exact Or.inl ((hPreIdx z).mp hz).1
    · exact Or.inr (List.mem_of_mem_tail hz)
    · exact Or.inl ((hSufIdx z).mp (List.mem_of_mem_tail hz)).1

/-- The `k`-th vertex of a forward cycle segment is the `k`-fold cyclic successor
of its start. -/
lemma cycSegWalk_getVert {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {u v : Fin L} {k : ℕ} (hk : k ≤ fdist u v) :
    (cycSegWalk hc u v).getVert k = cyc ((ProofGen.Conjecture199.next^[k]) u) := by
  have hkle : k ≤ (cycSegWalk hc u v).length := by
    rw [cycSegWalk_length]
    exact hk
  have hk' : k < (List.range (fdist u v + 1)).length := by
    rw [List.length_range]
    omega
  rw [Walk.getVert_eq_support_getElem _ hkle]
  have hsupp := cycSegWalk_support hc u v
  simp only [hsupp, List.getElem_map, List.getElem_range]

/-- The cycle edge from `cyc t` to `cyc (cSucc t)` belongs to the forward cycle
segment walk whenever `t` lies strictly before the segment endpoint. -/
lemma sym2_cyc_edge_mem_cycSegWalk_of_lt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {u v t : Fin L} (h : fdist u t < fdist u v) :
    s(cyc t, cyc (cSucc t)) ∈ (cycSegWalk hc u v).edges := by
  rw [Walk.mk_mem_edges_iff_exists]
  refine ⟨fdist u t, by rw [cycSegWalk_length]; exact h, ?_⟩
  have hget1 := cycSegWalk_getVert hc (u := u) (v := v) (k := fdist u t) (le_of_lt h)
  have hget2 := cycSegWalk_getVert hc (u := u) (v := v) (k := fdist u t + 1)
    (by omega)
  rw [hget1, hget2, next_iter_fdist]
  have hiter : (ProofGen.Conjecture199.next^[fdist u t + 1]) u =
      ProofGen.Conjecture199.next t := by
    rw [Function.iterate_succ_apply', next_iter_fdist]
  rw [hiter]
  rfl

/-- The cycle edge from `cyc t` to `cyc (cSucc t)` belongs to a reversed forward
cycle segment walk whenever `t` lies strictly before the segment endpoint. -/
lemma sym2_cyc_edge_mem_cycSegWalk_reverse_of_lt {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} (hc : IsCycleEmb G L cyc) {u v t : Fin L}
    (h : fdist u t < fdist u v) :
    s(cyc t, cyc (cSucc t)) ∈ (cycSegWalk hc u v).reverse.edges := by
  rw [Walk.edges_reverse, List.mem_reverse]
  exact sym2_cyc_edge_mem_cycSegWalk_of_lt hc h

/-- In a simple path, the two endpoints of an edge occurring on the path are
adjacent in the support list (in one of the two orders). -/
lemma idx_eq_succ_or_of_edge_mem {G : SimpleGraph V} {s t : V}
    (P : G.Walk s t) (hP : P.IsPath) {u v : V}
    (hu : u ∈ P.support) (hv : v ∈ P.support) (huv : u ≠ v)
    (he : s(u, v) ∈ P.edges) :
    P.support.idxOf v = P.support.idxOf u + 1 ∨
      P.support.idxOf u = P.support.idxOf v + 1 := by
  obtain ⟨k, hk, hks⟩ := (Walk.mk_mem_edges_iff_exists P).mp he
  have hnd : P.support.Nodup := hP.support_nodup
  have hlen : P.support.length = P.length + 1 := Walk.length_support P
  have hk1 : k < P.support.length := by omega
  have hk2 : k + 1 < P.support.length := by omega
  have hg1 : P.support[k]'hk1 = P.getVert k :=
    Walk.support_getElem_eq_getVert P hk1
  have hg2 : P.support[k + 1]'hk2 = P.getVert (k + 1) :=
    Walk.support_getElem_eq_getVert P hk2
  rw [Sym2.eq_iff] at hks
  rcases hks with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `getVert k = u`, `getVert (k+1) = v`
    have hku : P.support.idxOf u = k := by
      have hget : P.support[k]'hk1 = u := by rw [hg1, h1]
      have hidx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
      exact ((List.Nodup.getElem_inj_iff hnd).mp (hget.trans hidx.symm)).symm
    have hkv : P.support.idxOf v = k + 1 := by
      have hget : P.support[k + 1]'hk2 = v := by rw [hg2, h2]
      have hidx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
      exact ((List.Nodup.getElem_inj_iff hnd).mp (hget.trans hidx.symm)).symm
    exact Or.inl (by omega)
  · -- `getVert k = v`, `getVert (k+1) = u`
    have hkv : P.support.idxOf v = k := by
      have hget : P.support[k]'hk1 = v := by rw [hg1, h1]
      have hidx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
      exact ((List.Nodup.getElem_inj_iff hnd).mp (hget.trans hidx.symm)).symm
    have hku : P.support.idxOf u = k + 1 := by
      have hget : P.support[k + 1]'hk2 = u := by rw [hg2, h2]
      have hidx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
      exact ((List.Nodup.getElem_inj_iff hnd).mp (hget.trans hidx.symm)).symm
    exact Or.inr (by omega)

end ProofGen.Conjecture199.BJCompLemma12
