import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199ChvatalErdos
import ProofGen.Conjecture199.Conjecture199BJLemma1
import ProofGen.Conjecture199.Conjecture199BJCompStruct

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Arc Calculus (Module #43)

This module introduces the paper's notion of an **arc** (German *Bogen*): a path
between two vertices `x, y` of the longest cycle `C` whose interior avoids `C ∪ H`,
where `H` is a fixed component of `G - C`.  The interior of an arc may pass through
other components of `G - C`; this is exactly why the edge-only formalizations do not
suffice for the Bigalke–Jung chain.

We provide:
- `Arc G cyc H x y`: the arc relation;
- basic closure properties (`arc_refl`, `arc_symm`, `arc_of_adj`, `arc_of_walk`,
  `arc_trans`);
- a bridge from closed walks to the maximality of the longest cycle
  (`IsLongestCycle.le_of_cycleWalk`);
- explicit forward cycle-arc walks (`cycSegWalk`) with their length, path property
  and support description;
- the key maximality consequence: there is no **nontrivial** arc (length `≥ 2`)
  between two consecutive cycle vertices (`false_of_nontrivial_arc_consec`);
- the "common interior vertex" lemma: two arcs from consecutive cycle vertices
  cannot share an interior vertex (`false_of_arc_share_interior_of_consec`).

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

namespace ProofGen.Conjecture199.BJArc

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The arc relation -/

/-- `z` is a cycle vertex of `cyc`. -/
def Cmem {L : ℕ} (cyc : Fin L → V) (z : V) : Prop := ∃ i : Fin L, cyc i = z

/-- An **arc** from `x` to `y` with respect to the cycle `cyc` and the off-cycle
component `H`: a simple path whose interior vertices are neither on `cyc` nor in `H`. -/
structure Arc (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V) (x y : V) where
  p : G.Walk x y
  isPath : p.IsPath
  interior : ∀ z ∈ p.support, z ≠ x → z ≠ y → ¬ Cmem cyc z ∧ z ∉ H

namespace Arc

variable {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V} {x y : V}

def refl (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V) (x : V) :
    Arc G cyc H x x :=
  { p := Walk.nil
    isPath := Walk.IsPath.nil
    interior := by
      intro z hz h1 _
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact absurd hz h1 }

def symm (a : Arc G cyc H x y) : Arc G cyc H y x :=
  { p := a.p.reverse
    isPath := a.isPath.reverse
    interior := by
      intro z hz hzx hzy
      have hz' : z ∈ a.p.support := by simpa using hz
      exact a.interior z hz' hzy hzx }

def of_adj (h : G.Adj x y) : Arc G cyc H x y :=
  { p := Walk.cons h Walk.nil
    isPath := by
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_nil]
      simp [h.ne]
    interior := by
      intro z hz hzx hzy
      rw [Walk.support_cons, Walk.support_nil] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz
      · exact absurd hz hzx
      · exact absurd hz hzy }

lemma mem_support (a : Arc G cyc H x y) {z : V} (hz : z ∈ a.p.support) :
    z = x ∨ z = y ∨ (¬ Cmem cyc z ∧ z ∉ H) := by
  by_cases hx : z = x
  · exact Or.inl hx
  · by_cases hy : z = y
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr (a.interior z hz hx hy))

lemma mem_support_interior (a : Arc G cyc H x y) {z : V} (hz : z ∈ a.p.support)
    (hx : z ≠ x) (hy : z ≠ y) : ¬ Cmem cyc z ∧ z ∉ H :=
  a.interior z hz hx hy

/-- A walk whose support meets `cyc ∪ H` only at its endpoints yields an arc. -/
def ofWalk (w : G.Walk x y)
    (hw : ∀ z ∈ w.support, z ≠ x → z ≠ y → ¬ Cmem cyc z ∧ z ∉ H) :
    Arc G cyc H x y :=
  { p := w.toPath
    isPath := Walk.bypass_isPath w
    interior := by
      intro z hz hzx hzy
      exact hw z (Walk.support_toPath_subset_support w hz) hzx hzy }

/-- Concatenation of two arcs through a vertex `y` which is itself outside `cyc ∪ H`,
provided their interiors are disjoint. -/
def trans (a : Arc G cyc H x y) (b : Arc G cyc H y z)
    (hyC : ¬ Cmem cyc y) (hyH : y ∉ H)
    (hdisj : ∀ w ∈ b.p.support, w ≠ y → w ∉ a.p.support) :
    Arc G cyc H x z := by
  have hdisjTail : ∀ w ∈ b.p.support.tail, w ∉ a.p.support := by
    intro w hw hwa
    have hwS : w ∈ b.p.support := by
      rw [← Walk.cons_tail_support b.p]
      exact List.mem_cons_of_mem _ hw
    have hwy : w ≠ y := by
      intro he
      subst he
      have hnd := b.isPath.support_nodup
      rw [← Walk.cons_tail_support b.p] at hnd
      exact (List.nodup_cons.mp hnd).1 hw
    exact hdisj w hwS hwy hwa
  refine
    { p := a.p.append b.p
      isPath := ?_
      interior := ?_ }
  · rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨a.isPath.support_nodup, b.isPath.support_nodup.tail, ?_⟩
    intro w hwa w' hwb hww'
    subst hww'
    exact hdisjTail w hwb hwa
  · intro z hz hzx hzz
    rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with hza | hzb
    · by_cases hzy : z = y
      · subst hzy
        exact ⟨hyC, hyH⟩
      · exact a.interior z hza hzx hzy
    · have hzS : z ∈ b.p.support := by
        rw [← Walk.cons_tail_support b.p]
        exact List.mem_cons_of_mem _ hzb
      have hzy : z ≠ y := by
        intro he
        subst he
        have hnd := b.isPath.support_nodup
        rw [← Walk.cons_tail_support b.p] at hnd
        exact (List.nodup_cons.mp hnd).1 hzb
      exact b.interior z hzS hzy hzz

end Arc

/-! ## Bridging closed walks with the maximality of the longest cycle -/

/-- Convert `IsCycleEmb` to `CyclicEmb` (from the Chvátal–Erdős development). -/
abbrev toCyclicEmb {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} (hc : IsCycleEmb G L cyc) :
    CyclicEmb G L where
  hm := hc.1
  c := cyc
  inj := hc.2.1
  adj := fun i => hc.2.2 i

lemma cSucc_eq_next {L : ℕ} (i : Fin L) : cSucc i = ProofGen.Conjecture199.next i := rfl

/-- Any cycle walk has length at most the length of a longest cycle. -/
lemma IsLongestCycle.le_of_cycleWalk {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {v : V} {w : G.Walk v v} (hw : w.IsCycle) :
    w.length ≤ L := by
  let E : CyclicEmb G w.length := CyclicEmb.ofIsCycle hw
  have hc : IsCycleEmb G w.length E.c := by
    refine ⟨E.hm, E.inj, fun i => ?_⟩
    have hadj := E.adj i
    have hnext : cSucc i = ProofGen.Conjecture199.next i := cSucc_eq_next i
    rw [hnext]
    exact hadj
  exact hmax.2 w.length E.c hc

lemma false_of_cycleWalk_gt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {v : V} {w : G.Walk v v} (hw : w.IsCycle)
    (hlen : L < w.length) : False :=
  absurd (IsLongestCycle.le_of_cycleWalk hmax hw) (not_le.mpr hlen)

/-- **Two-path longer-cycle criterion.** If two internally disjoint simple paths join
the same two distinct vertices and the sum of their lengths exceeds `L`, then `cyc` was
not a longest cycle. -/
lemma false_of_two_paths {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {s t : V} {p q : G.Walk s t}
    (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : p.support.tail.Disjoint q.support.dropLast)
    (hlp : 1 < p.length) (hlq : 1 < q.length)
    (hlen : L < p.length + q.length) : False := by
  have hqrev : q.reverse.IsPath := hq.reverse
  have htail : q.reverse.support.tail = q.support.dropLast.reverse := by
    rw [Walk.support_reverse, List.tail_reverse]
  have hdisj' : p.support.tail.Disjoint q.reverse.support.tail := by
    rw [htail]
    exact List.disjoint_reverse_right.mpr hdisj
  have hcyc : (p.append q.reverse).IsCycle :=
    hp.isCycle_append hqrev hdisj' (by omega)
  have hlen' : (p.append q.reverse).length = p.length + q.length := by
    rw [Walk.length_append, Walk.length_reverse]
  exact false_of_cycleWalk_gt hmax hcyc (by omega)

/-- **Two-path longer-cycle criterion, opposite orientations.** `p : Walk s t` and
`q : Walk t s` are internally disjoint simple paths; if both have length at least `2`
and the sum exceeds `L`, then `cyc` is not a longest cycle. -/
lemma false_of_two_paths' {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {s t : V} {p : G.Walk s t} {q : G.Walk t s}
    (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : p.support.tail.Disjoint q.support.tail)
    (hlp : 1 < p.length) (hlq : 1 < q.length)
    (hlen : L < p.length + q.length) : False := by
  have hcyc : (p.append q).IsCycle := hp.isCycle_append hq hdisj (by omega)
  have hlen' : (p.append q).length = p.length + q.length := by
    rw [Walk.length_append]
  exact false_of_cycleWalk_gt hmax hcyc (by omega)

/-! ## Forward cycle segments as walks -/

/-- The forward walk along the embedded cycle `cyc` from `cyc i` to `cyc j`. -/
def cycSegWalk {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) (i j : Fin L) : G.Walk (cyc i) (cyc j) :=
  ((toCyclicEmb hc).arcWalk i (fdist i j)).copy rfl (by
    rw [CyclicEmb.iterNext_eq_iterate]
    exact congrArg cyc (next_iter_fdist i j))

lemma cycSegWalk_length {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) (i j : Fin L) :
    (cycSegWalk hc i j).length = fdist i j := by
  rw [cycSegWalk, Walk.length_copy]
  exact (toCyclicEmb hc).arcWalk_length i (fdist i j)

lemma cycSegWalk_support {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) (i j : Fin L) :
    (cycSegWalk hc i j).support =
      (List.range (fdist i j + 1)).map (fun s => cyc ((ProofGen.Conjecture199.next^[s]) i)) := by
  rw [cycSegWalk, Walk.support_copy, CyclicEmb.arcWalk_support]
  apply List.map_congr_left
  intro s _
  dsimp only [toCyclicEmb]
  rw [CyclicEmb.iterNext_eq_iterate]

lemma cycSegWalk_isPath {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) (i j : Fin L) :
    (cycSegWalk hc i j).IsPath := by
  rw [cycSegWalk, Walk.isPath_copy]
  exact (toCyclicEmb hc).arcWalk_isPath i (fdist_lt i j)

lemma cycSegWalk_mem_Cmem {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) (i j : Fin L) {z : V}
    (hz : z ∈ (cycSegWalk hc i j).support) : Cmem cyc z := by
  rw [cycSegWalk_support] at hz
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hz
  exact ⟨_, rfl⟩

lemma cycSegWalk_self {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) (i : Fin L) :
    (cycSegWalk hc i i).length = 0 := by
  rw [cycSegWalk_length]
  exact (fdist_eq_zero_iff).mpr rfl

/-- `fdist` from the successor of `i` back to `i` is `L - 1`. -/
lemma fdist_cSucc_self {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    fdist (cSucc i) i = L - 1 := by
  unfold fdist
  have hi := i.isLt
  have hval : (cSucc i).val = (i.val + 1) % L := rfl
  by_cases h : i.val + 1 < L
  · rw [hval, Nat.mod_eq_of_lt h]
    rw [ite_eq_right (by omega)]
    omega
  · have heq : i.val + 1 = L := by omega
    rw [hval, heq, Nat.mod_self]
    rw [ite_eq_left (Nat.zero_le _)]
    omega

lemma cSucc_ne_self {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : cSucc i ≠ i := by
  have h := CyclicEmb.next_ne (m := L) hL i
  exact h

/-! ## No nontrivial arc between consecutive cycle vertices -/

/-- **Maximality consequence:** an arc joining two consecutive vertices `cyc i` and
`cyc (cSucc i)` of a longest cycle cannot have path length `≥ 2`: replacing the edge by
such an arc would produce a strictly longer cycle. -/
theorem false_of_arc_length_ge_two_consec {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V} {i : Fin L}
    (a : Arc G cyc H (cyc i) (cyc (cSucc i))) (hlen : 2 ≤ a.p.length) : False := by
  have hL : 3 ≤ L := hmax.1.1
  let rest : G.Walk (cyc (cSucc i)) (cyc i) := cycSegWalk hmax.1 (cSucc i) i
  have hrestPath : rest.IsPath := cycSegWalk_isPath hmax.1 (cSucc i) i
  have hrestLen : rest.length = L - 1 := by
    rw [cycSegWalk_length]
    exact fdist_cSucc_self hL i
  have hdisj : a.p.support.tail.Disjoint rest.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have hzS : z ∈ a.p.support := by
      rw [← Walk.cons_tail_support a.p]
      exact List.mem_cons_of_mem _ hz1
    have hzx : z ≠ cyc i := by
      intro he
      subst he
      have hnd := a.isPath.support_nodup
      rw [← Walk.cons_tail_support a.p] at hnd
      exact (List.nodup_cons.mp hnd).1 hz1
    have hz2S : z ∈ rest.support := by
      rw [← Walk.cons_tail_support rest]
      exact List.mem_cons_of_mem _ hz2
    have hzy : z ≠ cyc (cSucc i) := by
      intro he
      subst he
      have hnd := hrestPath.support_nodup
      rw [← Walk.cons_tail_support rest] at hnd
      exact (List.nodup_cons.mp hnd).1 hz2
    rcases a.mem_support hzS with h1 | h2 | h3
    · exact hzx h1
    · exact hzy h2
    · exact h3.1 (cycSegWalk_mem_Cmem hmax.1 (cSucc i) i hz2S)
  have hlen : L < a.p.length + rest.length := by omega
  exact false_of_two_paths' hmax a.isPath hrestPath hdisj (by omega) (by omega) hlen

/-- Every arc between consecutive cycle vertices has path length exactly `1`
(it is the cycle edge). -/
theorem arc_consec_length_eq_one {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V} {i : Fin L}
    (a : Arc G cyc H (cyc i) (cyc (cSucc i))) : a.p.length = 1 := by
  have hL : 3 ≤ L := hmax.1.1
  have hne : cyc i ≠ cyc (cSucc i) := by
    intro h
    exact cSucc_ne_self hL i (hmax.1.2.1 h).symm
  have h0 : a.p.length ≠ 0 := by
    intro h
    exact hne (Walk.eq_of_length_eq_zero h)
  by_contra h1
  exact false_of_arc_length_ge_two_consec hmax a (by omega)

/-! ## Interior disjointness of arcs from consecutive cycle vertices -/

/-- Every non-endpoint vertex along an arc avoids `cyc ∪ H`. -/
lemma Arc.getVert_interior {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x y : V} (a : Arc G cyc H x y) {k : ℕ} (hk0 : 0 < k) (hkl : k < a.p.length) :
    ¬ Cmem cyc (a.p.getVert k) ∧ a.p.getVert k ∉ H := by
  have hmem := Walk.getVert_mem_support a.p k
  have hkx : a.p.getVert k ≠ x := by
    intro h
    have heq := (a.isPath.getVert_eq_start_iff (le_of_lt hkl)).mp h
    omega
  have hky : a.p.getVert k ≠ y := by
    intro h
    have heq := (a.isPath.getVert_eq_end_iff (le_of_lt hkl)).mp h
    omega
  exact a.interior _ hmem hkx hky

/-- The vertices of an initial segment `takeUntil z` of an arc, other than its start
vertex, avoid `cyc ∪ H`. -/
lemma Arc.takeUntil_interior {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x y : V} (a : Arc G cyc H x y) {z : V} (hz : z ∈ a.p.support)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    ∀ u ∈ (a.p.takeUntil z hz).support, u ≠ x → ¬ Cmem cyc u ∧ u ∉ H := by
  intro u hu hux
  have huS : u ∈ a.p.support := Walk.support_takeUntil_subset_support a.p hz hu
  have huy : u ≠ y := by
    intro h
    subst h
    exact Walk.endpoint_notMem_support_takeUntil a.isPath hz hzy.symm hu
  exact a.interior u huS hux huy

lemma Arc.takeUntil_getVert_interior {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y : V} (a : Arc G cyc H x y) {z : V} (hz : z ∈ a.p.support)
    (hzx : z ≠ x) (hzy : z ≠ y) {k : ℕ}
    (hk0 : 0 < k) (hkl : k < (a.p.takeUntil z hz).length) :
    ¬ Cmem cyc ((a.p.takeUntil z hz).getVert k) ∧
      (a.p.takeUntil z hz).getVert k ∉ H := by
  rw [Walk.getVert_takeUntil hz (le_of_lt hkl)]
  have hle := Walk.length_takeUntil_le_length a.p hz
  exact a.getVert_interior hk0 (by omega)

lemma Arc.takeUntil_end_interior {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y : V} (a : Arc G cyc H x y) {z : V} (hz : z ∈ a.p.support)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    ¬ Cmem cyc ((a.p.takeUntil z hz).getVert (a.p.takeUntil z hz).length) ∧
      (a.p.takeUntil z hz).getVert (a.p.takeUntil z hz).length ∉ H := by
  rw [Walk.getVert_length]
  exact a.interior z hz hzx hzy

/-- A path from `x` to `y` with `x ≠ y` whose edge set does not contain `s(x,y)`
has length at least `2`. -/
lemma IsPath.length_ge_two_of_no_edge {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (hne : x ≠ y) (hno : s(x, y) ∉ p.edges) : 2 ≤ p.length := by
  have hpos : 1 ≤ p.length := by
    by_contra h0
    have hlen0 : p.length = 0 := by omega
    exact hne (Walk.eq_of_length_eq_zero hlen0)
  by_contra hlt
  have hlen1 : p.length = 1 := by omega
  have hadj : G.Adj x y := Walk.adj_of_length_eq_one hlen1
  have hmem : s(x, y) ∈ p.edges := by
    cases p with
    | nil => simp at hlen1
    | cons h p' =>
      cases p' with
      | nil => simp
      | cons _ _ => simp at hlen1
  exact hno hmem

/-- **Common-interior impossibility.** Two arcs starting at consecutive cycle vertices
`cyc i` and `cyc (cSucc i)` cannot share an interior vertex (an interior vertex of an
arc is a vertex of its path other than the two endpoints). -/
theorem false_of_arc_share_interior_of_consec {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V} {i : Fin L} {y1 y2 z : V}
    (a : Arc G cyc H (cyc i) y1) (b : Arc G cyc H (cyc (cSucc i)) y2)
    (hz1 : z ∈ a.p.support) (hzx1 : z ≠ cyc i) (hzy1 : z ≠ y1)
    (hz2 : z ∈ b.p.support) (hzx2 : z ≠ cyc (cSucc i)) (hzy2 : z ≠ y2) : False := by
  have hL : 3 ≤ L := hmax.1.1
  have hne : cyc i ≠ cyc (cSucc i) := by
    intro h
    exact cSucc_ne_self hL i (hmax.1.2.1 h).symm
  let pre1 : G.Walk (cyc i) z := a.p.takeUntil z hz1
  let pre2 : G.Walk (cyc (cSucc i)) z := b.p.takeUntil z hz2
  let w : G.Walk (cyc i) (cyc (cSucc i)) := pre1.append pre2.reverse
  have hwint : ∀ u ∈ w.support, u ≠ cyc i → u ≠ cyc (cSucc i) →
      ¬ Cmem cyc u ∧ u ∉ H := by
    intro u hu hux hux2
    rw [Walk.support_append] at hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact a.takeUntil_interior hz1 hzx1 hzy1 u h1 hux
    · have huS : u ∈ pre2.reverse.support := List.mem_of_mem_tail h2
      have huS' : u ∈ pre2.support := by simpa using huS
      have hpre2Path : pre2.reverse.IsPath := (b.isPath.takeUntil hz2).reverse
      have huz : u ≠ z := by
        intro h
        subst h
        have hnd := hpre2Path.support_nodup
        rw [← Walk.cons_tail_support pre2.reverse] at hnd
        exact (List.nodup_cons.mp hnd).1 h2
      exact b.takeUntil_interior hz2 hzx2 hzy2 u huS' hux2
  -- Helper: every interior `getVert` of `w` avoids `cyc ∪ H`.
  have hmiddle : ∀ k : ℕ, 0 < k → k < w.length → ¬ Cmem cyc (w.getVert k) ∧ w.getVert k ∉ H := by
    intro k hk0 hklt
    have hwlen : w.length = pre1.length + pre2.length := by
      rw [Walk.length_append, Walk.length_reverse]
    by_cases hkp : k ≤ pre1.length
    · have hwk : w.getVert k = pre1.getVert k := by
        rw [Walk.getVert_append' pre1 pre2.reverse k]
        rw [ite_eq_left hkp]
      rw [hwk]
      by_cases hkeq : k = pre1.length
      · rw [hkeq, Walk.getVert_length pre1]
        exact a.interior z hz1 hzx1 hzy1
      · have hklt' : k < pre1.length := by omega
        exact a.takeUntil_getVert_interior hz1 hzx1 hzy1 hk0 hklt'
    · have hklt' : k < pre1.length + pre2.length := by omega
      have hknot : ¬ k < pre1.length := by omega
      have hwk : w.getVert k = pre2.reverse.getVert (k - pre1.length) := by
        rw [Walk.getVert_append pre1 pre2.reverse k]
        rw [ite_eq_right hknot]
      rw [hwk, Walk.getVert_reverse]
      have hjpos : 0 < k - pre1.length := by omega
      have hjlt : k - pre1.length < pre2.length := by omega
      have hmpos : 0 < pre2.length - (k - pre1.length) := by omega
      have hmlt : pre2.length - (k - pre1.length) < pre2.length := by omega
      exact b.takeUntil_getVert_interior hz2 hzx2 hzy2 hmpos hmlt
  -- `pre1` has positive length and so does `pre2`, hence `w.length ≥ 2`.
  have hpre1pos : 0 < pre1.length := by
    by_contra h0
    have hlen0 : pre1.length = 0 := by omega
    exact hzx1 (Walk.eq_of_length_eq_zero (p := pre1) hlen0).symm
  have hpre2pos : 0 < pre2.length := by
    by_contra h0
    have hlen0 : pre2.length = 0 := by omega
    exact hzx2 (Walk.eq_of_length_eq_zero (p := pre2) hlen0).symm
  have hwlen2 : 2 ≤ w.length := by
    rw [Walk.length_append, Walk.length_reverse]
    omega
  -- The edge `s(cyc i, cyc (cSucc i))` does not occur in `w`.
  have hnoedge : s(cyc i, cyc (cSucc i)) ∉ w.edges := by
    intro he
    obtain ⟨k, hk, hks⟩ := (Walk.mk_mem_edges_iff_exists w).mp he
    rw [Sym2.eq_iff] at hks
    rcases hks with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hk0 : k = 0
      · have hmem2 : Cmem cyc (w.getVert (k + 1)) := by
          rw [h2]; exact ⟨cSucc i, rfl⟩
        by_cases hlt : k + 1 < w.length
        · exact (hmiddle (k + 1) (by omega) hlt).1 hmem2
        · omega
      · have hmem1 : Cmem cyc (w.getVert k) := by
          rw [h1]; exact ⟨i, rfl⟩
        exact (hmiddle k (by omega) hk).1 hmem1
    · by_cases hk0 : k = 0
      · have hx1 : w.getVert k = cyc i := by
          rw [hk0]
          exact Walk.getVert_zero w
        rw [hx1] at h1
        exact hne h1
      · have hmem2 : Cmem cyc (w.getVert k) := by
          rw [h1]; exact ⟨cSucc i, rfl⟩
        exact (hmiddle k (by omega) hk).1 hmem2
  -- Hence `w.toPath` still has length at least `2`.
  let wp : G.Walk (cyc i) (cyc (cSucc i)) := w.toPath
  have htNoEdge : s(cyc i, cyc (cSucc i)) ∉ wp.edges := by
    intro he
    exact hnoedge (Walk.edges_toPath_subset_edges w he)
  have htLen : 2 ≤ wp.length :=
    IsPath.length_ge_two_of_no_edge (Walk.bypass_isPath w) hne htNoEdge
  let arc : Arc G cyc H (cyc i) (cyc (cSucc i)) := Arc.ofWalk w hwint
  exact false_of_arc_length_ge_two_consec hmax arc htLen

end ProofGen.Conjecture199.BJArc
