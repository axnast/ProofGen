import ProofGen.Conjecture199.Conjecture199BJCompSegBoundary

/-!
# WOWII Conjecture 199 — Off-cycle joined finset (Module #151)

The off-cycle part of Bigalke–Jung's separator side `A` for Lemmas 8/9:
vertices reachable from a strict interior vertex of the segment `L_1` by a
simple path whose non-start vertices avoid the cycle and the distinguished
component `H`.  `H` itself is thereby excluded from `A` and serves as the
missed witness in the closed-set criterion (Module #63).

1. `mem_offJoinedFinset`: membership characterization.
2. `offJoined_closed_edge_offcycle`: closure under edges to off-cycle
   vertices outside `H` (append the edge, or take a prefix if already met).
3. `arc_of_offJoined_adj_cycle`: an edge from a joined vertex to a cycle
   vertex yields a genuine `Arc` from the segment interior (via `Arc.ofWalk`),
   so (6) applies.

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

namespace ProofGen.Conjecture199.BJCompOffJoined

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Off-cycle vertices joined to the strict interior of segment `(a, b)` by a
simple path avoiding the cycle and `H` (except at the start vertex). -/
noncomputable def offJoinedFinset (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (a b : Fin L) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => ¬ Cmem cyc z ∧ ∃ s : Fin L,
    InInner a b s ∧ ∃ p : G.Walk (cyc s) z, p.IsPath ∧
      ∀ w ∈ p.support, w ≠ cyc s → ¬ Cmem cyc w ∧ w ∉ H)

lemma mem_offJoinedFinset {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L} {z : V} :
    z ∈ offJoinedFinset G cyc H a b ↔ ¬ Cmem cyc z ∧ ∃ s : Fin L,
      InInner a b s ∧ ∃ p : G.Walk (cyc s) z, p.IsPath ∧
        ∀ w ∈ p.support, w ≠ cyc s → ¬ Cmem cyc w ∧ w ∉ H := by
  classical
  simp only [offJoinedFinset, Finset.mem_filter, Finset.mem_univ, true_and]

lemma not_mem_H_of_mem_offJoined {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L} {z : V}
    (hz : z ∈ offJoinedFinset G cyc H a b) : z ∉ H := by
  obtain ⟨hzC, s, _hs, p, _hp, hcond⟩ := mem_offJoinedFinset.mp hz
  have hzs : z ≠ cyc s := fun h => hzC (h ▸ ⟨s, rfl⟩)
  exact (hcond z (Walk.end_mem_support p) hzs).2

lemma not_Cmem_of_mem_offJoined {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L} {z : V}
    (hz : z ∈ offJoinedFinset G cyc H a b) : ¬ Cmem cyc z :=
  (mem_offJoinedFinset.mp hz).1

/-- Closure under edges to off-cycle vertices outside `H`: appending the edge
(or taking the prefix up to `y` if the joining path already passes through
`y`) stays inside the joined finset. -/
theorem offJoined_closed_edge_offcycle {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {a b : Fin L}
    {x y : V} (hx : x ∈ offJoinedFinset G cyc H a b)
    (hadj : G.Adj x y) (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    y ∈ offJoinedFinset G cyc H a b := by
  classical
  obtain ⟨hxC, s, hs, p, hp, hcond⟩ := mem_offJoinedFinset.mp hx
  refine mem_offJoinedFinset.mpr ⟨hyC, s, hs, ?_⟩
  by_cases hy_mem : y ∈ p.support
  · refine ⟨p.takeUntil y hy_mem, hp.takeUntil hy_mem, ?_⟩
    intro w hw hwne
    exact hcond w (Walk.support_takeUntil_subset_support p hy_mem hw) hwne
  · have hxy : x ≠ y := hadj.ne
    have hy_tail : y ∉ p.support.tail := fun h => hy_mem (List.mem_of_mem_tail h)
    have hpath : (p.append (Walk.cons hadj Walk.nil)).IsPath := by
      have hstart : cyc s ∉ (Walk.cons hadj Walk.nil).support.tail := by
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_singleton]
        intro hEq
        exact hyC ⟨s, hEq⟩
      have hdisj : p.support.tail.Disjoint
          (Walk.cons hadj Walk.nil).support.tail := by
        rw [List.disjoint_left]
        intro w hw1 hw2
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_singleton] at hw2
        exact hy_tail (hw2 ▸ hw1)
      exact isPath_append_of_tail_disjoint hp
        (Arc.of_adj (cyc := cyc) (H := H) hadj).isPath hstart hdisj
    refine ⟨p.append (Walk.cons hadj Walk.nil), hpath, ?_⟩
    intro w hw hwne
    rw [Walk.support_append, List.mem_append] at hw
    rcases hw with hw | hw
    · exact hcond w hw hwne
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.mem_singleton] at hw
      exact hw ▸ ⟨hyC, hyH⟩

/-- An edge from a joined vertex to a cycle vertex yields an `Arc` from the
segment interior to that cycle vertex. -/
theorem arc_of_offJoined_adj_cycle {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {a b : Fin L}
    {x : V} (hx : x ∈ offJoinedFinset G cyc H a b)
    {t : Fin L} (hadj : G.Adj x (cyc t)) :
    ∃ s : Fin L, InInner a b s ∧ Nonempty (Arc G cyc H (cyc s) (cyc t)) := by
  classical
  obtain ⟨hxC, s, hs, p, hp, hcond⟩ := mem_offJoinedFinset.mp hx
  refine ⟨s, hs, ⟨Arc.ofWalk (p.append (Walk.cons hadj Walk.nil)) ?_⟩⟩
  intro w hw hwne1 hwne2
  rw [Walk.support_append, List.mem_append] at hw
  rcases hw with hw | hw
  · exact hcond w hw hwne1
  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.mem_singleton] at hw
    subst hw
    exact absurd rfl hwne2

end ProofGen.Conjecture199.BJCompOffJoined
