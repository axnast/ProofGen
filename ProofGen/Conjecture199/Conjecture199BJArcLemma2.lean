import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJArc
import ProofGen.Conjecture199.Conjecture199BJComponent
import ProofGen.Conjecture199.Conjecture199BJCompStruct

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Arc Lemma 2 (Module #44)

This module develops the component-level arc infrastructure and starts the
Bigalke–Jung arc chain with the non-crossing Lemma 2.

Main ingredients:
- `HPath G cyc H x y`: an `H`-path between two cycle vertices (simple path with
  interior contained in `H`);
- `exists_HPath`: every two distinct attachment vertices of a connected component
  `H` are joined by an `H`-path with an explicit interior witness in `H`;
- cyclic-order predicates `OnOpen` / `BetweenIdx`;
- `false_of_cycle_containing`: if a cycle walk contains every vertex of the
  longest cycle and at least one vertex outside it, contradiction;
- Lemma 2 (all three clauses) in terms of cyclic indices and attachment witnesses.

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

namespace ProofGen.Conjecture199.BJArcLemma2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## H-paths between attachments -/

/-- An `H`-path between two cycle vertices: a simple path whose interior lies in `H`. -/
structure HPath (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V) (x y : V) where
  p : G.Walk x y
  isPath : p.IsPath
  interior_H : ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ H

/-- Reverse an `H`-path. -/
def HPath.symm {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x y : V} (P : HPath G cyc H x y) : HPath G cyc H y x :=
  { p := P.p.reverse
    isPath := P.isPath.reverse
    interior_H := by
      intro z hz hzy hzx
      have hz' : z ∈ P.p.support := by simpa using hz
      exact P.interior_H z hz' hzx hzy }

/-- Every pair of distinct attachment vertices of a connected off-cycle component `H`
is joined by an `H`-path, which has an explicit interior witness in `H`. -/
lemma exists_HPath {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hcyc : Function.Injective cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    {a b : Fin L} (ha : AttIdx G cyc H a) (hb : AttIdx G cyc H b) (hab : a ≠ b) :
    ∃ P : HPath G cyc H (cyc a) (cyc b),
      ∃ z, z ∈ P.p.support ∧ z ≠ cyc a ∧ z ≠ cyc b ∧ z ∈ H := by
  obtain ⟨hxa, hxaH, hxa_adj⟩ := ha
  obtain ⟨hxb, hxbH, hxb_adj⟩ := hb
  let u : {v : V // v ∈ (H : Set V)} := ⟨hxa, hxaH⟩
  let v : {v : V // v ∈ (H : Set V)} := ⟨hxb, hxbH⟩
  obtain ⟨p, hp⟩ := hconn.exists_isPath u v
  let f : G.induce (H : Set V) →g G :=
    { toFun := Subtype.val
      map_rel' := fun h => h }
  let q : G.Walk (cyc a) hxb := Walk.cons hxa_adj (p.map f)
  let w : G.Walk (cyc a) (cyc b) := q.concat hxb_adj.symm
  have hq_sup : q.support = cyc a :: (p.map f).support := by
    rw [Walk.support_cons]
  have hw_sup : w.support = q.support ++ [cyc b] := by
    rw [Walk.support_concat]
  have hpmap_sup : (p.map f).support = p.support.map (fun y : {v : V // v ∈ (H : Set V)} => (y : V)) := by
    rw [Walk.support_map]
    rfl
  have hp_sup_nodup : p.support.Nodup := hp.support_nodup
  have hpmap_nodup : (p.map f).support.Nodup := by
    rw [hpmap_sup]
    exact hp_sup_nodup.map Subtype.val_injective
  have hx_not_p : cyc a ∉ (p.map f).support := by
    rw [hpmap_sup]
    intro hm
    obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hm
    exact hdisj y.val y.property a hyeq
  have hxney : cyc a ≠ cyc b := fun h => hab (hcyc h)
  have hq_nodup : q.support.Nodup := by
    rw [hq_sup]
    exact List.nodup_cons.mpr ⟨hx_not_p, hpmap_nodup⟩
  have hb_not_q : cyc b ∉ q.support := by
    rw [hq_sup]
    intro hm
    rcases List.mem_cons.mp hm with h | h
    · exact hxney h.symm
    · rw [hpmap_sup] at h
      obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp h
      exact hdisj y.val y.property b hyeq
  have hw_nodup : w.support.Nodup := by
    rw [hw_sup, List.nodup_append]
    refine ⟨hq_nodup, by simp, ?_⟩
    intro z hz u hu hzu
    rw [List.mem_singleton] at hu
    subst hu
    exact hb_not_q (hzu ▸ hz)
  let P : HPath G cyc H (cyc a) (cyc b) :=
    { p := w
      isPath := by rw [Walk.isPath_def]; exact hw_nodup
      interior_H := by
        intro z hz hzx hzy
        rw [hw_sup] at hz
        rcases List.mem_append.mp hz with hzq | hzb
        · rw [hq_sup] at hzq
          rcases List.mem_cons.mp hzq with rfl | hzp
          · exact absurd rfl hzx
          · rw [hpmap_sup] at hzp
            obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hzp
            exact hyeq ▸ y.property
        · rw [List.mem_singleton] at hzb
          exact absurd hzb hzy }
  refine ⟨P, hxa, ?_, ?_, ?_, ?_⟩
  · have hu_mem : u ∈ p.support := Walk.start_mem_support p
    have hx_mem_p : hxa ∈ (p.map f).support := by
      rw [hpmap_sup]
      exact List.mem_map.mpr ⟨u, hu_mem, rfl⟩
    change hxa ∈ w.support
    rw [hw_sup]
    exact List.mem_append.mpr (Or.inl (by
      rw [hq_sup]
      exact List.mem_cons_of_mem _ hx_mem_p))
  · exact hdisj hxa hxaH a
  · exact hdisj hxa hxaH b
  · exact hxaH

/-- Membership in a forward cycle segment in terms of forward cyclic distance. -/
lemma mem_cycSegWalk_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {i j t : Fin L} :
    cyc t ∈ (cycSegWalk hc i j).support ↔ fdist i t ≤ fdist i j := by
  rw [cycSegWalk_support]
  constructor
  · intro h
    obtain ⟨s, hs, hst⟩ := List.mem_map.mp h
    rw [List.mem_range] at hs
    have hsle : s ≤ fdist i j := by omega
    have hval : (next^[s]) i = t := hc.2.1 hst
    have hslt : s < L := by
      have := fdist_lt i j
      omega
    have hfdlt : fdist i t < L := fdist_lt i t
    have heq : (next^[s]) i = (next^[fdist i t]) i := by
      rw [hval, next_iter_fdist]
    have hseq : s = fdist i t := (next_iter_eq_iff hslt hfdlt).mp heq
    omega
  · intro hle
    have hmem : fdist i t ∈ List.range (fdist i j + 1) := by
      rw [List.mem_range]
      omega
    exact List.mem_map.mpr ⟨fdist i t, hmem, by rw [next_iter_fdist]⟩

/-! ## Cyclic position coordinate relative to a base vertex -/

/-- Position of a cycle index relative to `base` (in `0 .. L-1`). -/
def pos {L : ℕ} (base t : Fin L) : ℕ := fdist base t

lemma pos_lt {L : ℕ} (base t : Fin L) : pos base t < L := fdist_lt base t

lemma pos_self {L : ℕ} (base : Fin L) : pos base base = 0 := fdist_eq_zero_iff.mpr rfl

lemma pos_injective {L : ℕ} (base : Fin L) : Function.Injective (pos base) := by
  intro a b hab
  have ha : (next^[pos base a]) base = a := by simpa [pos] using next_iter_fdist base a
  have hb : (next^[pos base b]) base = b := by simpa [pos] using next_iter_fdist base b
  have e : (next^[pos base a]) base = (next^[pos base b]) base := by rw [hab]
  rw [ha, hb] at e
  exact e

/-- Forward distance from `a` to `b` when `b` is at least as far as `a` from `base`. -/
lemma fdist_eq_sub_of_pos_le {L : ℕ} (base a b : Fin L)
    (h : pos base a ≤ pos base b) :
    fdist a b = pos base b - pos base a := by
  let s := pos base b - pos base a
  have hpa : pos base a < L := pos_lt base a
  have hpb : pos base b < L := pos_lt base b
  have hs_lt : s < L := by omega
  have hstep : (next^[s]) a = b := by
    have ha : (next^[pos base a]) base = a := by simpa [pos] using next_iter_fdist base a
    have hb : (next^[pos base b]) base = b := by simpa [pos] using next_iter_fdist base b
    calc (next^[s]) a = (next^[s]) ((next^[pos base a]) base) := by rw [ha]
      _ = (next^[s + pos base a]) base := by rw [← Function.iterate_add_apply]
      _ = (next^[pos base b]) base := by congr 1; omega
      _ = b := hb
  have hf : fdist a b < L := fdist_lt a b
  have hfd := next_iter_fdist a b
  have heq : (next^[s]) a = (next^[fdist a b]) a := by rw [hstep, hfd]
  exact ((next_iter_eq_iff hs_lt hf).mp heq).symm

/-- Forward distance from `a` to `b` when `b` lies before `a` relative to `base`. -/
lemma fdist_eq_wrap_of_pos_gt {L : ℕ} (base a b : Fin L)
    (h : pos base b < pos base a) :
    fdist a b = L - pos base a + pos base b := by
  let s := L - pos base a + pos base b
  have hpa : pos base a < L := pos_lt base a
  have hpb : pos base b < L := pos_lt base b
  have hs_lt : s < L := by omega
  have hback : (next^[L - pos base a]) a = base := by
    have ha : (next^[pos base a]) base = a := by simpa [pos] using next_iter_fdist base a
    calc (next^[L - pos base a]) a = (next^[L - pos base a]) ((next^[pos base a]) base) := by rw [ha]
      _ = (next^[(L - pos base a) + pos base a]) base := by rw [← Function.iterate_add_apply]
      _ = (next^[L]) base := by congr 1; omega
      _ = base := next_iter_self base
  have hstep : (next^[s]) a = b := by
    have hb : (next^[pos base b]) base = b := by simpa [pos] using next_iter_fdist base b
    calc (next^[s]) a = (next^[pos base b]) ((next^[L - pos base a]) a) := by
          rw [show s = pos base b + (L - pos base a) by omega, Function.iterate_add_apply]
      _ = (next^[pos base b]) base := by rw [hback]
      _ = b := hb
  have hf : fdist a b < L := fdist_lt a b
  have hfd := next_iter_fdist a b
  have heq : (next^[s]) a = (next^[fdist a b]) a := by rw [hstep, hfd]
  exact ((next_iter_eq_iff hs_lt hf).mp heq).symm

/-- Segment membership as an interval of `pos base` coordinates (non-wrapping case). -/
lemma mem_cycSegWalk_of_pos_le {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {base a b t : Fin L} (hab : pos base a ≤ pos base b) :
    cyc t ∈ (cycSegWalk hc a b).support ↔
      pos base a ≤ pos base t ∧ pos base t ≤ pos base b := by
  rw [mem_cycSegWalk_iff]
  have hd : fdist a b = pos base b - pos base a := fdist_eq_sub_of_pos_le base a b hab
  rw [hd]
  constructor
  · intro hle
    by_cases hta : pos base a ≤ pos base t
    · have hdt : fdist a t = pos base t - pos base a := fdist_eq_sub_of_pos_le base a t hta
      rw [hdt] at hle
      exact ⟨hta, by omega⟩
    · have hgt : pos base t < pos base a := by omega
      have hdt : fdist a t = L - pos base a + pos base t := fdist_eq_wrap_of_pos_gt base a t hgt
      rw [hdt] at hle
      have hpb : pos base b < L := pos_lt base b
      omega
  · intro hle
    have hdt : fdist a t = pos base t - pos base a := fdist_eq_sub_of_pos_le base a t hle.1
    rw [hdt]
    omega

lemma mem_cycSegWalk_reverse_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {a b t : Fin L} :
    cyc t ∈ (cycSegWalk hc a b).reverse.support ↔
      cyc t ∈ (cycSegWalk hc a b).support := by
  rw [Walk.support_reverse]
  simp

/-! ## Cycle-segment membership and cycle-containing criterion -/

/-- Every cycle walk containing all vertices of a longest cycle plus one further
vertex is strictly longer than the longest cycle, hence impossible. -/
lemma false_of_cycle_containing {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {v : V} {w : G.Walk v v} (hw : w.IsCycle)
    (hC : ∀ i : Fin L, cyc i ∈ w.support.tail)
    {z : V} (hzC : ¬ Cmem cyc z) (hz : z ∈ w.support.tail) : False := by
  let S : Finset V := Finset.univ.image cyc ∪ {z}
  have hz_not_image : z ∉ Finset.univ.image cyc := by
    intro hm
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
    exact hzC ⟨i, hi⟩
  have hS_card : S.card = L + 1 := by
    rw [Finset.card_union_of_disjoint]
    · have himg : (Finset.univ.image cyc).card = L := by
        rw [Finset.card_image_of_injective _ hmax.1.2.1]
        simp
      rw [himg, Finset.card_singleton]
    · exact Finset.disjoint_singleton_right.mpr hz_not_image
  have hsub : S ⊆ w.support.tail.toFinset := by
    intro x hx
    rw [List.mem_toFinset]
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx1
      exact hC i
    · rw [Finset.mem_singleton] at hx2
      subst hx2
      exact hz
  have hle := Finset.card_le_card hsub
  have htail_card : (w.support.tail.toFinset).card = w.length := by
    rw [List.toFinset_card_of_nodup hw.support_nodup]
    rw [List.length_tail, Walk.length_support]
    omega
  have hlen_ge : L + 1 ≤ w.length := by
    rw [← hS_card, ← htail_card]
    exact hle
  exact false_of_cycleWalk_gt hmax hw (by omega)

/-- `k` lies strictly on the forward arc from `i` to `j` (both endpoints omitted). -/
def OnOpen {L : ℕ} (i j k : Fin L) : Prop :=
  0 < fdist i k ∧ fdist i k < fdist i j

/-- With `x₂ = x₁⁺`, any two distinct further vertices lie on one of the two open
arcs from `x₂`. -/
lemma onOpen_or_of_ne {L : ℕ} {i2 j1 j2 : Fin L}
    (hx2j1 : i2 ≠ j1) (hx2j2 : i2 ≠ j2) (hj12 : j1 ≠ j2) :
    OnOpen i2 j1 j2 ∨ OnOpen i2 j2 j1 := by
  unfold OnOpen
  have h1 : 0 < fdist i2 j1 := fdist_pos_of_ne hx2j1
  have h2 : 0 < fdist i2 j2 := fdist_pos_of_ne hx2j2
  have hne : fdist i2 j1 ≠ fdist i2 j2 := by
    intro h
    have e1 := next_iter_fdist i2 j1
    have e2 := next_iter_fdist i2 j2
    rw [h] at e1
    exact hj12 (e1.symm.trans e2)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    exact ⟨h1, hlt⟩
  · left
    exact ⟨h2, hgt⟩

/-! ## Elementary order and support helpers -/

/-- Advancing a forward distance past a successor adds one (unless wrapping onto `i`). -/
lemma fdist_cSucc_eq_succ {L : ℕ} {i a : Fin L} (h : i ≠ cSucc a) :
    fdist i (cSucc a) = fdist i a + 1 := by
  have hlt : fdist i a + 1 < L := by
    have hle := fdist_lt i a
    by_contra hge
    have hLpos : 0 < L := by omega
    have heq : fdist i a = L - 1 := by omega
    have hnext : next ((next^[L - 1]) i) = i := by
      have hself' : (next^[L - 1 + 1]) i = i := by
        have hL : L - 1 + 1 = L := by omega
        rw [hL]
        exact next_iter_self i
      rwa [Function.iterate_succ_apply'] at hself'
    have hcp : (next^[L - 1]) i = cPred i := by
      apply cSucc_injective
      rw [cSucc_cPred]
      exact hnext
    have ha : a = (next^[L - 1]) i := by
      have hfd := next_iter_fdist i a
      rw [heq] at hfd
      exact hfd.symm
    have hca : cSucc a = i := by
      rw [ha, hcp, cSucc_cPred]
    exact h hca.symm
  let s := fdist i a
  have hstep : (next^[s + 1]) i = cSucc a := by
    have hs : (next^[s]) i = a := by simpa [s] using next_iter_fdist i a
    calc (next^[s + 1]) i = next ((next^[s]) i) := by
          rw [show s + 1 = s.succ by omega, Function.iterate_succ_apply']
      _ = next a := by rw [hs]
      _ = cSucc a := (cSucc_eq_next a).symm
  have hfd := next_iter_fdist i (cSucc a)
  have heq : (next^[s + 1]) i = (next^[fdist i (cSucc a)]) i := by
    rw [hstep, hfd]
  exact ((next_iter_eq_iff hlt (fdist_lt i (cSucc a))).mp heq).symm

lemma fdist_cPred_eq_sub {L : ℕ} {i b : Fin L} (h : i ≠ b) :
    fdist i (cPred b) = fdist i b - 1 := by
  have h' : i ≠ cSucc (cPred b) := by
    simpa [cSucc_cPred] using h
  have hsucc := fdist_cSucc_eq_succ (i := i) (a := cPred b) h'
  rw [cSucc_cPred] at hsucc
  have hpos : 1 ≤ fdist i b := fdist_pos_of_ne h
  omega

/-- A vertex of a closed non-nil walk belongs to the tail of its support. -/
lemma mem_tail_support_of_closed {G : SimpleGraph V} {v : V} {w : G.Walk v v}
    (hw : ¬ w.Nil) {z : V} (hz : z ∈ w.support) : z ∈ w.support.tail := by
  cases w with
  | nil => exact absurd (by simp) hw
  | cons h p =>
      rw [Walk.support_cons] at hz
      rw [Walk.support_cons, List.tail_cons]
      rcases List.mem_cons.mp hz with rfl | hzp
      · exact Walk.end_mem_support p
      · exact hzp

/-- The start vertex of a path is not in the tail of its support. -/
lemma start_not_mem_tail {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons h p' =>
      have hnd := hp.support_nodup
      rw [Walk.support_cons] at hnd
      rw [Walk.support_cons, List.tail_cons]
      exact (List.nodup_cons.mp hnd).1

/-- The tail of an arc from `cyc i` to `cyc j` is disjoint from the tail of a
cycle segment starting at `cyc j`. -/
lemma Arc.tail_disjoint_seg_tail {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {i j k : Fin L} (hc : IsCycleEmb G L cyc)
    (a : Arc G cyc H (cyc i) (cyc j))
    (hs : (cycSegWalk hc j k).IsPath) :
    a.p.support.tail.Disjoint (cycSegWalk hc j k).support.tail := by
  rw [List.disjoint_left]
  intro z hza hzs
  have hzS : z ∈ a.p.support := List.mem_of_mem_tail hza
  have hzseg_mem : z ∈ (cycSegWalk hc j k).support := List.mem_of_mem_tail hzs
  have hzC : Cmem cyc z := cycSegWalk_mem_Cmem hc j k hzseg_mem
  have hne_i : z ≠ cyc i := by
    intro he
    subst he
    exact start_not_mem_tail a.isPath hza
  by_cases hzj : z = cyc j
  · subst hzj
    exact start_not_mem_tail hs hzs
  · exact (a.interior z hzS hne_i hzj).1 hzC

/-! ## Position formulas and length bounds -/

lemma pos_cSucc_self {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : pos i (cSucc i) = 1 := by
  have hne : i ≠ cSucc i := (cSucc_ne_self hL i).symm
  have h := fdist_cSucc_eq_succ (i := i) (a := i) hne
  have h0 : fdist i i = 0 := fdist_eq_zero_iff.mpr rfl
  simpa [pos, h0] using h

lemma pos_cSucc_of_ne {L : ℕ} {base a : Fin L} (h : cSucc a ≠ base) :
    pos base (cSucc a) = pos base a + 1 := by
  have h' : base ≠ cSucc a := h.symm
  simpa [pos] using fdist_cSucc_eq_succ (i := base) (a := a) h'

lemma pos_eq_pred_of_cSucc_eq_base {L : ℕ} (hL : 3 ≤ L) {base a : Fin L}
    (ha : cSucc a = base) : pos base a = L - 1 := by
  have hbase_ne_a : base ≠ a := by
    intro h
    rw [h] at ha
    exact cSucc_ne_self hL a ha
  have hspos : 0 < pos base a := by
    simpa [pos] using fdist_pos_of_ne hbase_ne_a
  have hslt : pos base a < L := pos_lt base a
  have hnext : (next^[pos base a + 1]) base = base := by
    have hstep : (next^[pos base a]) base = a := by
      simpa [pos] using next_iter_fdist base a
    calc (next^[pos base a + 1]) base = next ((next^[pos base a]) base) := by
          rw [Function.iterate_succ_apply']
      _ = next a := by rw [hstep]
      _ = cSucc a := (cSucc_eq_next a).symm
      _ = base := ha
  by_cases hlt : pos base a + 1 < L
  · have hiff := (next_iter_eq_self_iff (i := base) (t := pos base a + 1) (le_of_lt hlt)).mp hnext
    omega
  · omega

lemma pos_cPred_of_ne {L : ℕ} {base a : Fin L} (h : base ≠ a) :
    pos base (cPred a) = pos base a - 1 := by
  simpa [pos] using fdist_cPred_eq_sub (i := base) (b := a) h

lemma cycSegWalk_length_eq_pos_sub {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {base u v : Fin L} (huv : pos base u ≤ pos base v) :
    (cycSegWalk hc u v).length = pos base v - pos base u := by
  rw [cycSegWalk_length]
  exact fdist_eq_sub_of_pos_le base u v huv

lemma cycSegWalk_length_eq_pos_wrap {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {base u v : Fin L} (huv : pos base v < pos base u) :
    (cycSegWalk hc u v).length = L - pos base u + pos base v := by
  rw [cycSegWalk_length]
  exact fdist_eq_wrap_of_pos_gt base u v huv

lemma isPath_one_le_length_of_ne {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (hne : x ≠ y) : 1 ≤ p.length := by
  by_contra h
  have h0 : p.length = 0 := by omega
  exact hne (Walk.eq_of_length_eq_zero h0)

/-- A simple path with an interior vertex has length at least two. -/
lemma isPath_length_ge_two_of_mem_support {G : SimpleGraph V} {x y z : V}
    {p : G.Walk x y} (hp : p.IsPath) (hz : z ∈ p.support)
    (hzx : z ≠ x) (hzy : z ≠ y) : 2 ≤ p.length := by
  cases p with
  | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact absurd hz hzx
  | cons h q =>
      cases q with
      | nil =>
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact absurd rfl hzx
          · exact absurd rfl hzy
      | cons h' q' =>
          simp only [Walk.length_cons]
          omega

/-- An `H`-path with an interior witness has length at least two. -/
lemma HPath.length_ge_two {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L} (P : HPath G cyc H (cyc a) (cyc b))
    {z : V} (hz : z ∈ P.p.support) (hza : z ≠ cyc a) (hzb : z ≠ cyc b) :
    2 ≤ P.p.length :=
  isPath_length_ge_two_of_mem_support P.isPath hz hza hzb

/-! ## Tail classification for arcs, H-paths and cycle segments -/

/-- If an interior vertex of an `H`-path lies on the cycle, it is the endpoint. -/
lemma HPath.Cmem_of_mem_tail {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L}
    (P : HPath G cyc H (cyc a) (cyc b))
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    {z : V} (hz : z ∈ P.p.support.tail) (hzC : Cmem cyc z) : z = cyc b := by
  have hzS : z ∈ P.p.support := List.mem_of_mem_tail hz
  have hza : z ≠ cyc a := fun h => start_not_mem_tail P.isPath (h ▸ hz)
  by_cases hzb : z = cyc b
  · exact hzb
  · obtain ⟨i, hi⟩ := hzC
    have hzH := P.interior_H z hzS hza hzb
    exact absurd hi.symm (hdisj z hzH i)

/-- A non-cycle vertex in the tail of an `H`-path belongs to `H`. -/
lemma HPath.mem_H_of_mem_tail {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L}
    (P : HPath G cyc H (cyc a) (cyc b))
    {z : V} (hz : z ∈ P.p.support.tail) (hzC : ¬ Cmem cyc z) : z ∈ H := by
  have hzS : z ∈ P.p.support := List.mem_of_mem_tail hz
  have hza : z ≠ cyc a := fun h => start_not_mem_tail P.isPath (h ▸ hz)
  have hzb : z ≠ cyc b := fun h => hzC ⟨b, h.symm⟩
  exact P.interior_H z hzS hza hzb

/-- If a vertex in the tail of an arc whose endpoint lies on the cycle is a
cycle vertex, it is the endpoint. -/
lemma arc_Cmem_of_mem_tail {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y : V}
    (a : Arc G cyc H x y) (hyC : Cmem cyc y) {z : V}
    (hz : z ∈ a.p.support.tail) (hzC : Cmem cyc z) : z = y := by
  have hzS : z ∈ a.p.support := List.mem_of_mem_tail hz
  have hzx : z ≠ x := fun h => start_not_mem_tail a.isPath (h ▸ hz)
  by_cases hzy : z = y
  · exact hzy
  · exact absurd hzC (a.interior z hzS hzx hzy).1

/-- A non-cycle vertex in the tail of an arc whose endpoint lies on the cycle
avoids `H`. -/
lemma arc_not_mem_H_of_mem_tail {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y : V}
    (a : Arc G cyc H x y) (hyC : Cmem cyc y) {z : V}
    (hz : z ∈ a.p.support.tail) (hzC : ¬ Cmem cyc z) : z ∉ H := by
  have hzS : z ∈ a.p.support := List.mem_of_mem_tail hz
  have hzx : z ≠ x := fun h => start_not_mem_tail a.isPath (h ▸ hz)
  have hzy : z ≠ y := fun h => hzC (h ▸ hyC)
  exact (a.interior z hzS hzx hzy).2

/-- For a simple walk, membership in the support tail is membership in the
support and non-equality with the start vertex. -/
lemma mem_tail_iff_of_isPath {G : SimpleGraph V} {x y : V} {q : G.Walk x y}
    (hq : q.IsPath) {z : V} :
    z ∈ q.support.tail ↔ z ∈ q.support ∧ z ≠ x := by
  constructor
  · intro hz
    exact ⟨List.mem_of_mem_tail hz, fun h => start_not_mem_tail hq (h ▸ hz)⟩
  · rintro ⟨hzS, hzx⟩
    rw [← Walk.cons_tail_support] at hzS
    rcases List.mem_cons.mp hzS with h | h
    · exact absurd h hzx
    · exact h

/-- If a vertex in the tail of a reversed arc is a cycle vertex, it is the
start vertex of the original arc. -/
lemma arc_reverse_Cmem_of_mem_tail {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y : V}
    (a : Arc G cyc H x y) (hxC : Cmem cyc x) {z : V}
    (hz : z ∈ a.p.reverse.support.tail) (hzC : Cmem cyc z) : z = x := by
  have hzS : z ∈ a.p.support := by
    have := List.mem_of_mem_tail hz
    simpa using this
  have hzy : z ≠ y := fun h => start_not_mem_tail a.isPath.reverse (h ▸ hz)
  rcases a.mem_support hzS with hx | hy | hinter
  · exact hx
  · exact absurd hy hzy
  · exact absurd hzC hinter.1

/-- A non-cycle vertex in the tail of a reversed arc avoids `H`. -/
lemma arc_reverse_not_mem_H_of_mem_tail {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y : V}
    (a : Arc G cyc H x y) (hxC : Cmem cyc x) (hyC : Cmem cyc y) {z : V}
    (hz : z ∈ a.p.reverse.support.tail) (hzC : ¬ Cmem cyc z) : z ∉ H := by
  have hzS : z ∈ a.p.support := by
    have := List.mem_of_mem_tail hz
    simpa using this
  have hzx : z ≠ x := fun h => hzC (h ▸ hxC)
  have hzy : z ≠ y := fun h => hzC (h ▸ hyC)
  exact (a.interior z hzS hzx hzy).2

/-- Tail membership in a forward cycle segment, in terms of cyclic order. -/
lemma mem_cycSegWalk_tail_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {u v t : Fin L} :
    cyc t ∈ (cycSegWalk hc u v).support.tail ↔
      fdist u t ≤ fdist u v ∧ t ≠ u := by
  rw [mem_tail_iff_of_isPath (cycSegWalk_isPath hc u v)]
  constructor
  · rintro ⟨hzS, htu⟩
    exact ⟨(mem_cycSegWalk_iff hc).mp hzS, fun h => htu (congrArg cyc h)⟩
  · rintro ⟨hle, htu⟩
    exact ⟨(mem_cycSegWalk_iff hc).mpr hle, fun h => htu (hc.2.1 h)⟩

/-- Tail membership in a reversed cycle segment. -/
lemma mem_cycSegWalk_reverse_tail_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {u v t : Fin L} :
    cyc t ∈ (cycSegWalk hc u v).reverse.support.tail ↔
      fdist u t ≤ fdist u v ∧ t ≠ v := by
  have hp := (cycSegWalk_isPath hc u v).reverse
  rw [mem_tail_iff_of_isPath hp]
  have hmem : cyc t ∈ (cycSegWalk hc u v).reverse.support ↔
      cyc t ∈ (cycSegWalk hc u v).support := by
    simp
  constructor
  · rintro ⟨hzS, htv⟩
    rw [hmem] at hzS
    exact ⟨(mem_cycSegWalk_iff hc).mp hzS, fun h => htv (congrArg cyc h)⟩
  · rintro ⟨hle, htv⟩
    exact ⟨hmem.mpr ((mem_cycSegWalk_iff hc).mpr hle), fun h => htv (hc.2.1 h)⟩

/-- Non-wrapping forward segment tails as `pos` intervals. -/
lemma mem_cycSegWalk_tail_pos_of_le {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {base u v t : Fin L}
    (huv : pos base u ≤ pos base v) :
    cyc t ∈ (cycSegWalk hc u v).support.tail ↔
      pos base u < pos base t ∧ pos base t ≤ pos base v := by
  rw [mem_cycSegWalk_tail_iff hc]
  have hduv : fdist u v = pos base v - pos base u :=
    fdist_eq_sub_of_pos_le base u v huv
  rw [hduv]
  constructor
  · rintro ⟨hfd, hne⟩
    have hpt : pos base t < L := pos_lt base t
    have hpu : pos base u < L := pos_lt base u
    have hpv : pos base v < L := pos_lt base v
    by_cases hcase : pos base u ≤ pos base t
    · refine ⟨lt_of_le_of_ne hcase (fun he => hne (pos_injective base he.symm)), ?_⟩
      have hdt : fdist u t = pos base t - pos base u :=
        fdist_eq_sub_of_pos_le base u t hcase
      rw [hdt] at hfd
      omega
    · have hgt : pos base t < pos base u := by omega
      have hdt : fdist u t = L - pos base u + pos base t :=
        fdist_eq_wrap_of_pos_gt base u t hgt
      rw [hdt] at hfd
      omega
  · rintro ⟨hlt, hle⟩
    have hle' : pos base u ≤ pos base t := le_of_lt hlt
    have hne : t ≠ u := by
      intro he
      rw [he] at hlt
      exact lt_irrefl _ hlt
    have hdt : fdist u t = pos base t - pos base u :=
      fdist_eq_sub_of_pos_le base u t hle'
    exact ⟨by omega, hne⟩

/-- Wrapping forward segment tails as `pos` intervals. -/
lemma mem_cycSegWalk_tail_pos_of_gt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {base u v t : Fin L}
    (huv : pos base v < pos base u) :
    cyc t ∈ (cycSegWalk hc u v).support.tail ↔
      pos base u < pos base t ∨ pos base t ≤ pos base v := by
  rw [mem_cycSegWalk_tail_iff hc]
  have hduv : fdist u v = L - pos base u + pos base v :=
    fdist_eq_wrap_of_pos_gt base u v huv
  rw [hduv]
  constructor
  · rintro ⟨hfd, hne⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hle_u, hgt_v⟩ := hcon
    have hne_tu : pos base t ≠ pos base u := fun he => hne (pos_injective base he)
    have hlt_tu : pos base t < pos base u := lt_of_le_of_ne hle_u hne_tu
    have hdt : fdist u t = L - pos base u + pos base t :=
      fdist_eq_wrap_of_pos_gt base u t hlt_tu
    rw [hdt] at hfd
    omega
  · rintro (hgt | hle)
    · have hle_ut : pos base u ≤ pos base t := le_of_lt hgt
      have hne : t ≠ u := by
        intro he
        rw [he] at hgt
        exact lt_irrefl _ hgt
      have hdt : fdist u t = pos base t - pos base u :=
        fdist_eq_sub_of_pos_le base u t hle_ut
      have hpt : pos base t < L := pos_lt base t
      exact ⟨by rw [hdt]; omega, hne⟩
    · have hlt_tu : pos base t < pos base u := lt_of_le_of_lt hle huv
      have hne : t ≠ u := by
        intro he
        rw [he] at hlt_tu
        exact lt_irrefl _ hlt_tu
      have hdt : fdist u t = L - pos base u + pos base t :=
        fdist_eq_wrap_of_pos_gt base u t hlt_tu
      exact ⟨by rw [hdt]; omega, hne⟩

/-- Non-wrapping reversed segment tails as `pos` intervals. -/
lemma mem_cycSegWalk_reverse_tail_pos_of_le {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {base u v t : Fin L}
    (huv : pos base u ≤ pos base v) :
    cyc t ∈ (cycSegWalk hc u v).reverse.support.tail ↔
      pos base u ≤ pos base t ∧ pos base t < pos base v := by
  rw [mem_cycSegWalk_reverse_tail_iff hc]
  have hduv : fdist u v = pos base v - pos base u :=
    fdist_eq_sub_of_pos_le base u v huv
  rw [hduv]
  constructor
  · rintro ⟨hfd, hne⟩
    have hpt : pos base t < L := pos_lt base t
    have hpu : pos base u < L := pos_lt base u
    have hpv : pos base v < L := pos_lt base v
    have hle_u : pos base u ≤ pos base t := by
      by_contra hnot
      have hlt : pos base t < pos base u := by omega
      have hdt : fdist u t = L - pos base u + pos base t :=
        fdist_eq_wrap_of_pos_gt base u t hlt
      rw [hdt] at hfd
      omega
    have hlt_v : pos base t < pos base v := by
      have hdt : fdist u t = pos base t - pos base u :=
        fdist_eq_sub_of_pos_le base u t hle_u
      rw [hdt] at hfd
      exact lt_of_le_of_ne (by omega) (fun he => hne (pos_injective base he))
    exact ⟨hle_u, hlt_v⟩
  · rintro ⟨hle_u, hlt_v⟩
    have hle_v : pos base t ≤ pos base v := le_of_lt hlt_v
    have hne : t ≠ v := by
      intro he
      rw [he] at hlt_v
      exact lt_irrefl _ hlt_v
    have hdt : fdist u t = pos base t - pos base u :=
      fdist_eq_sub_of_pos_le base u t hle_u
    exact ⟨by rw [hdt]; omega, hne⟩

/-- Wrapping reversed segment tails as `pos` intervals. -/
lemma mem_cycSegWalk_reverse_tail_pos_of_gt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {base u v t : Fin L}
    (huv : pos base v < pos base u) :
    cyc t ∈ (cycSegWalk hc u v).reverse.support.tail ↔
      pos base u ≤ pos base t ∨ pos base t < pos base v := by
  rw [mem_cycSegWalk_reverse_tail_iff hc]
  have hduv : fdist u v = L - pos base u + pos base v :=
    fdist_eq_wrap_of_pos_gt base u v huv
  rw [hduv]
  constructor
  · rintro ⟨hfd, hne⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hlt_u, hle_v⟩ := hcon
    have hne_tv : pos base t ≠ pos base v := fun he => hne (pos_injective base he)
    have hgt_v : pos base v < pos base t := lt_of_le_of_ne hle_v hne_tv.symm
    have hlt : pos base t < pos base u := hlt_u
    have hdt : fdist u t = L - pos base u + pos base t :=
      fdist_eq_wrap_of_pos_gt base u t hlt
    rw [hdt] at hfd
    omega
  · rintro (hle_u | hlt_v)
    · have hdt : fdist u t = pos base t - pos base u :=
        fdist_eq_sub_of_pos_le base u t hle_u
      have hne : t ≠ v := by
        intro he
        rw [he] at hle_u
        omega
      have hpt : pos base t < L := pos_lt base t
      exact ⟨by rw [hdt]; omega, hne⟩
    · have hlt : pos base t < pos base u := lt_trans hlt_v huv
      have hdt : fdist u t = L - pos base u + pos base t :=
        fdist_eq_wrap_of_pos_gt base u t hlt
      have hne : t ≠ v := by
        intro he
        rw [he] at hlt_v
        exact lt_irrefl _ hlt_v
      exact ⟨by rw [hdt]; omega, hne⟩

/-- Every vertex in the tail of a cycle segment lies on the cycle. -/
lemma cycSegWalk_tail_mem_Cmem {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) (u v : Fin L) {z : V}
    (hz : z ∈ (cycSegWalk hc u v).support.tail) : Cmem cyc z :=
  cycSegWalk_mem_Cmem hc u v (List.mem_of_mem_tail hz)

/-- Every vertex in the tail of a reversed cycle segment lies on the cycle. -/
lemma cycSegWalk_reverse_tail_mem_Cmem {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) (u v : Fin L) {z : V}
    (hz : z ∈ (cycSegWalk hc u v).reverse.support.tail) : Cmem cyc z := by
  apply cycSegWalk_mem_Cmem hc u v
  simpa using List.mem_of_mem_tail hz

/-- An arc tail is disjoint from a walk tail consisting only of cycle vertices,
provided the arc endpoint is not in that tail. -/
lemma arc_tail_disjoint_of_tail_C {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y : V} (a : Arc G cyc H x y) (hyC : Cmem cyc y)
    {u v : V} {w : G.Walk u v}
    (hwC : ∀ t ∈ w.support.tail, Cmem cyc t)
    (hy_not : y ∉ w.support.tail) :
    a.p.support.tail.Disjoint w.support.tail := by
  rw [List.disjoint_left]
  intro z hza hzw
  have hzC := hwC z hzw
  have hzy := arc_Cmem_of_mem_tail a hyC hza hzC
  exact hy_not (hzy ▸ hzw)

/-- An `H`-path tail is disjoint from a walk tail consisting only of cycle
vertices, provided the `H`-path endpoint is not in that tail. -/
lemma HPath.tail_disjoint_of_tail_C {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L} (P : HPath G cyc H (cyc a) (cyc b))
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    {u v : V} {w : G.Walk u v}
    (hwC : ∀ t ∈ w.support.tail, Cmem cyc t)
    (hb_not : cyc b ∉ w.support.tail) :
    P.p.support.tail.Disjoint w.support.tail := by
  rw [List.disjoint_left]
  intro z hzP hzw
  have hzC := hwC z hzw
  have hzb := P.Cmem_of_mem_tail hdisj hzP hzC
  exact hb_not (hzb ▸ hzw)

/-- An arc tail is disjoint from an `H`-path tail when their cycle endpoints
are distinct. -/
lemma arc_tail_disjoint_HPath_tail {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x : V} {j : Fin L} {a b : Fin L}
    (B : Arc G cyc H x (cyc j)) (P : HPath G cyc H (cyc a) (cyc b))
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    (hjb : cyc j ≠ cyc b) :
    B.p.support.tail.Disjoint P.p.support.tail := by
  rw [List.disjoint_left]
  intro z hzB hzP
  by_cases hzC : Cmem cyc z
  · have hzj := arc_Cmem_of_mem_tail B ⟨j, rfl⟩ hzB hzC
    have hzb := P.Cmem_of_mem_tail hdisj hzP hzC
    exact hjb (hzj.symm.trans hzb)
  · have hzH : z ∈ H := P.mem_H_of_mem_tail hzP hzC
    exact (arc_not_mem_H_of_mem_tail B ⟨j, rfl⟩ hzB hzC) hzH

/-- Tails of two arcs from consecutive cycle vertices are disjoint. -/
lemma arc_tail_disjoint_arc_of_consec {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {i : Fin L} {y1 y2 : V}
    (hmax : IsLongestCycle G L cyc)
    (B1 : Arc G cyc H (cyc i) y1) (B2 : Arc G cyc H (cyc (cSucc i)) y2)
    (hy1C : Cmem cyc y1) (hy2C : Cmem cyc y2) (hyne : y1 ≠ y2) :
    B1.p.support.tail.Disjoint B2.p.support.tail := by
  rw [List.disjoint_left]
  intro z hz1 hz2
  by_cases hzC : Cmem cyc z
  · have h1 := arc_Cmem_of_mem_tail B1 hy1C hz1 hzC
    have h2 := arc_Cmem_of_mem_tail B2 hy2C hz2 hzC
    exact hyne (h1.symm.trans h2)
  · have hzS1 : z ∈ B1.p.support := List.mem_of_mem_tail hz1
    have hzS2 : z ∈ B2.p.support := List.mem_of_mem_tail hz2
    have hzx1 : z ≠ cyc i := fun h => start_not_mem_tail B1.isPath (h ▸ hz1)
    have hzy1 : z ≠ y1 := fun h => hzC (h ▸ hy1C)
    have hzx2 : z ≠ cyc (cSucc i) := fun h => start_not_mem_tail B2.isPath (h ▸ hz2)
    have hzy2 : z ≠ y2 := fun h => hzC (h ▸ hy2C)
    exact false_of_arc_share_interior_of_consec hmax B1 B2 hzS1 hzx1 hzy1 hzS2 hzx2 hzy2

/-- An arc tail is disjoint from a reversed arc tail when the first arc's
endpoint differs from the reversed arc's start endpoint. -/
lemma arc_tail_disjoint_reverse_arc_of_consec {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {i : Fin L} {y1 y2 : V}
    (hmax : IsLongestCycle G L cyc)
    (B1 : Arc G cyc H (cyc i) y1) (B2 : Arc G cyc H (cyc (cSucc i)) y2)
    (hy1C : Cmem cyc y1) (hy2C : Cmem cyc y2) (hne : y1 ≠ cyc (cSucc i)) :
    B1.p.support.tail.Disjoint B2.p.reverse.support.tail := by
  rw [List.disjoint_left]
  intro z hz1 hz2
  by_cases hzC : Cmem cyc z
  · have h1 := arc_Cmem_of_mem_tail B1 hy1C hz1 hzC
    have h2 := arc_reverse_Cmem_of_mem_tail B2 ⟨cSucc i, rfl⟩ hz2 hzC
    exact hne (h1.symm.trans h2)
  · have hzS1 : z ∈ B1.p.support := List.mem_of_mem_tail hz1
    have hzS2 : z ∈ B2.p.support := by
      have h := List.mem_of_mem_tail hz2
      simpa using h
    have hzx1 : z ≠ cyc i := fun h => start_not_mem_tail B1.isPath (h ▸ hz1)
    have hzy1 : z ≠ y1 := fun h => hzC (h ▸ hy1C)
    have hzx2 : z ≠ cyc (cSucc i) := fun h => hzC (h ▸ ⟨cSucc i, rfl⟩)
    have hzy2 : z ≠ y2 := fun h => hzC (h ▸ hy2C)
    exact false_of_arc_share_interior_of_consec hmax B1 B2 hzS1 hzx1 hzy1 hzS2 hzx2 hzy2

/-- A reversed arc tail is disjoint from a cycle-vertex walk tail when the
reversed arc's start vertex is not in that tail. -/
lemma arc_reverse_tail_disjoint_of_tail_C {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x : V} {j : Fin L}
    (B : Arc G cyc H x (cyc j)) (hxC : Cmem cyc x)
    {u v : V} {w : G.Walk u v}
    (hwC : ∀ t ∈ w.support.tail, Cmem cyc t)
    (hx_not : x ∉ w.support.tail) :
    B.p.reverse.support.tail.Disjoint w.support.tail := by
  rw [List.disjoint_left]
  intro z hzB hzW
  have hzC := hwC z hzW
  have hzx := arc_reverse_Cmem_of_mem_tail B hxC hzB hzC
  exact hx_not (hzx ▸ hzW)

/-- A reversed arc tail is disjoint from an `H`-path tail when the reversed
arc's start endpoint differs from the `H`-path endpoint. -/
lemma arc_reverse_tail_disjoint_HPath_tail {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x : V} {j : Fin L} {a b : Fin L}
    (B : Arc G cyc H x (cyc j)) (P : HPath G cyc H (cyc a) (cyc b))
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    (hxC : Cmem cyc x) (hxb : x ≠ cyc b) :
    B.p.reverse.support.tail.Disjoint P.p.support.tail := by
  rw [List.disjoint_left]
  intro z hzB hzP
  by_cases hzC : Cmem cyc z
  · have hzx := arc_reverse_Cmem_of_mem_tail B hxC hzB hzC
    have hzb := P.Cmem_of_mem_tail hdisj hzP hzC
    exact hxb (hzx.symm.trans hzb)
  · have hzH : z ∈ H := P.mem_H_of_mem_tail hzP hzC
    exact (arc_reverse_not_mem_H_of_mem_tail B hxC ⟨j, rfl⟩ hzB hzC) hzH

/-! ## Composing paths and closed cycles -/

lemma support_tail_append_walk {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) :
    (p.append q).support.tail = p.support.tail ++ q.support.tail := by
  rw [Walk.support_append]
  exact List.tail_append_of_ne_nil (Walk.support_ne_nil p)

/-- Append two paths when their tails are disjoint and the first start is not
in the second tail. -/
lemma isPath_append_of_tail_disjoint {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath)
    (hstart : a ∉ q.support.tail) (hdisj : p.support.tail.Disjoint q.support.tail) :
    (p.append q).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨hp, hq.tail, ?_⟩
  rw [← Walk.cons_tail_support p]
  exact List.disjoint_cons_left.mpr ⟨hstart, hdisj⟩

/-- Append three paths. -/
lemma isPath_append3 {G : SimpleGraph V} {a b c d : V}
    (p : G.Walk a b) (q : G.Walk b c) (r : G.Walk c d)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hap : a ∉ q.support.tail) (har : a ∉ r.support.tail)
    (hdpq : p.support.tail.Disjoint q.support.tail)
    (hdpr : p.support.tail.Disjoint r.support.tail)
    (hdqr : q.support.tail.Disjoint r.support.tail) :
    ((p.append q).append r).IsPath := by
  have hpq : (p.append q).IsPath :=
    isPath_append_of_tail_disjoint hp hq hap hdpq
  apply isPath_append_of_tail_disjoint hpq hr har
  rw [support_tail_append_walk]
  rw [List.disjoint_append_left]
  exact ⟨hdpr, hdqr⟩

/-- A six-piece closed walk split into two three-piece paths has disjoint
tails when all six piece tails are pairwise disjoint. -/
lemma tails_disjoint_append3 {G : SimpleGraph V} {v0 v1 v2 v3 v4 v5 : V}
    (w1 : G.Walk v0 v1) (w2 : G.Walk v1 v2) (w3 : G.Walk v2 v3)
    (w4 : G.Walk v3 v4) (w5 : G.Walk v4 v5) (w6 : G.Walk v5 v0)
    (hd14 : w1.support.tail.Disjoint w4.support.tail)
    (hd15 : w1.support.tail.Disjoint w5.support.tail)
    (hd16 : w1.support.tail.Disjoint w6.support.tail)
    (hd24 : w2.support.tail.Disjoint w4.support.tail)
    (hd25 : w2.support.tail.Disjoint w5.support.tail)
    (hd26 : w2.support.tail.Disjoint w6.support.tail)
    (hd34 : w3.support.tail.Disjoint w4.support.tail)
    (hd35 : w3.support.tail.Disjoint w5.support.tail)
    (hd36 : w3.support.tail.Disjoint w6.support.tail) :
    ((w1.append w2).append w3).support.tail.Disjoint
      ((w4.append w5).append w6).support.tail := by
  rw [List.disjoint_left]
  intro z hzP hzQ
  rw [support_tail_append_walk (w1.append w2) w3,
    support_tail_append_walk w1 w2] at hzP
  rw [support_tail_append_walk (w4.append w5) w6,
    support_tail_append_walk w4 w5] at hzQ
  simp only [List.mem_append] at hzP hzQ
  rcases hzP with (h1 | h2) | h3
  · rcases hzQ with (h4 | h5) | h6
    · exact hd14 h1 h4
    · exact hd15 h1 h5
    · exact hd16 h1 h6
  · rcases hzQ with (h4 | h5) | h6
    · exact hd24 h2 h4
    · exact hd25 h2 h5
    · exact hd26 h2 h6
  · rcases hzQ with (h4 | h5) | h6
    · exact hd34 h3 h4
    · exact hd35 h3 h5
    · exact hd36 h3 h6

/-- **Six-piece cycle contradiction.** Six paths forming a simple cycle whose
total length exceeds `L` contradict maximality of `cyc`. -/
lemma false_of_six_pieces {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {v0 v1 v2 v3 v4 v5 : V}
    (w1 : G.Walk v0 v1) (w2 : G.Walk v1 v2) (w3 : G.Walk v2 v3)
    (w4 : G.Walk v3 v4) (w5 : G.Walk v4 v5) (w6 : G.Walk v5 v0)
    (hp1 : w1.IsPath) (hp2 : w2.IsPath) (hp3 : w3.IsPath)
    (hp4 : w4.IsPath) (hp5 : w5.IsPath) (hp6 : w6.IsPath)
    (hv02 : v0 ∉ w2.support.tail) (hv03 : v0 ∉ w3.support.tail)
    (hv35 : v3 ∉ w5.support.tail) (hv36 : v3 ∉ w6.support.tail)
    (hd12 : w1.support.tail.Disjoint w2.support.tail)
    (hd13 : w1.support.tail.Disjoint w3.support.tail)
    (hd14 : w1.support.tail.Disjoint w4.support.tail)
    (hd15 : w1.support.tail.Disjoint w5.support.tail)
    (hd16 : w1.support.tail.Disjoint w6.support.tail)
    (hd23 : w2.support.tail.Disjoint w3.support.tail)
    (hd24 : w2.support.tail.Disjoint w4.support.tail)
    (hd25 : w2.support.tail.Disjoint w5.support.tail)
    (hd26 : w2.support.tail.Disjoint w6.support.tail)
    (hd34 : w3.support.tail.Disjoint w4.support.tail)
    (hd35 : w3.support.tail.Disjoint w5.support.tail)
    (hd36 : w3.support.tail.Disjoint w6.support.tail)
    (hd45 : w4.support.tail.Disjoint w5.support.tail)
    (hd46 : w4.support.tail.Disjoint w6.support.tail)
    (hd56 : w5.support.tail.Disjoint w6.support.tail)
    (hlP : 1 < ((w1.append w2).append w3).length)
    (hlQ : 1 < ((w4.append w5).append w6).length)
    (hlen : L < w1.length + w2.length + w3.length +
      w4.length + w5.length + w6.length) : False := by
  let P := (w1.append w2).append w3
  let Q := (w4.append w5).append w6
  have hP : P.IsPath :=
    isPath_append3 w1 w2 w3 hp1 hp2 hp3 hv02 hv03 hd12 hd13 hd23
  have hQ : Q.IsPath :=
    isPath_append3 w4 w5 w6 hp4 hp5 hp6 hv35 hv36 hd45 hd46 hd56
  have hPQ : P.support.tail.Disjoint Q.support.tail :=
    tails_disjoint_append3 w1 w2 w3 w4 w5 w6 hd14 hd15 hd16 hd24 hd25 hd26 hd34 hd35 hd36
  have hlen' : L < P.length + Q.length := by
    rw [Walk.length_append, Walk.length_append, Walk.length_append, Walk.length_append]
    omega
  exact false_of_two_paths' hmax hP hQ hPQ hlP hlQ hlen'

/-! ## The four crossing-cycle contradictions for Lemma 2 -/

/-- **Lemma 2 crossing, U-U case.** Two arcs from consecutive cycle vertices
`cyc i1`, `cyc (cSucc i1)` into successors of attachments cannot cross. -/
lemma false_cross_UU {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    {i1 i2 j1 j2 a1 a2 : Fin L}
    (hi2 : i2 = cSucc i1)
    (ha1 : AttIdx G cyc H a1) (ha2 : AttIdx G cyc H a2)
    (hj1 : j1 = cSucc a1) (hj2 : j2 = cSucc a2)
    (h_i1j1 : j1 ≠ i1) (h_j1i2 : j1 ≠ i2)
    (h_i1j2 : j2 ≠ i1) (h_j2i2 : j2 ≠ i2) (h_j12 : j1 ≠ j2)
    (hcross : fdist i1 j1 < fdist i1 j2)
    (B1 : Arc G cyc H (cyc i1) (cyc j1))
    (B2 : Arc G cyc H (cyc i2) (cyc j2)) : False := by
  subst i2
  have hL : 3 ≤ L := hmax.1.1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let base := i1
  have hpos_i2 : pos base (cSucc i1) = 1 := pos_cSucc_self hL i1
  have hp1_ne0 : pos base j1 ≠ 0 := by
    intro h
    apply h_i1j1
    apply pos_injective base
    rw [h, pos_self]
  have hp1_ne1 : pos base j1 ≠ 1 := by
    intro h
    apply h_j1i2
    apply pos_injective base
    rw [h, hpos_i2]
  have hp2_ne0 : pos base j2 ≠ 0 := by
    intro h
    apply h_i1j2
    apply pos_injective base
    rw [h, pos_self]
  have hp2_ne1 : pos base j2 ≠ 1 := by
    intro h
    apply h_j2i2
    apply pos_injective base
    rw [h, hpos_i2]
  have hp12 : pos base j1 < pos base j2 := by
    simpa [pos, base] using hcross
  have hp1_ge : 2 ≤ pos base j1 := by omega
  have hp2_ge : 2 ≤ pos base j2 := by omega
  have hbase_j1 : base ≠ j1 := by
    intro h
    exact h_i1j1 h.symm
  have hbase_j2 : base ≠ j2 := by
    intro h
    exact h_i1j2 h.symm
  have ha12 : a1 ≠ a2 := by
    intro h
    apply h_j12
    rw [hj1, hj2, h]
  have ha1_cpred : a1 = cPred j1 := by rw [hj1, cPred_cSucc]
  have ha2_cpred : a2 = cPred j2 := by rw [hj2, cPred_cSucc]
  have hpos_a1 : pos base a1 = pos base j1 - 1 := by
    rw [ha1_cpred]
    exact pos_cPred_of_ne hbase_j1
  have hpos_a2 : pos base a2 = pos base j2 - 1 := by
    rw [ha2_cpred]
    exact pos_cPred_of_ne hbase_j2
  have hgap : pos base j1 + 1 < pos base j2 := by
    by_contra hnot
    have heq : pos base j2 = pos base j1 + 1 := by omega
    have hpa2 : pos base a2 = pos base j1 := by rw [hpos_a2, heq]; omega
    have ha2j1 : a2 = j1 := pos_injective base hpa2
    have hcon : AttIdx G cyc H (cSucc a1) := by
      rw [← hj1, ← ha2j1]
      exact ha2
    exact false_of_att_consec hmax hconn hdisj ha1 hcon
  have h_j1_a2_le : pos base j1 ≤ pos base a2 := by omega
  have h_i2_a1_le : pos base (cSucc i1) ≤ pos base a1 := by omega
  have hwrap3 : pos base i1 < pos base j2 := by
    have h0 : pos base i1 = 0 := pos_self base
    omega
  obtain ⟨HP, z, hz_sup, hz_na1, hz_na2, hz_H⟩ :=
    exists_HPath hcyc hconn hdisj ha1 ha2 ha12
  let Hrev : HPath G cyc H (cyc a2) (cyc a1) := HP.symm
  let S1 : G.Walk (cyc j1) (cyc a2) := cycSegWalk hc j1 a2
  let S2 : G.Walk (cyc a1) (cyc (cSucc i1)) :=
    (cycSegWalk hc (cSucc i1) a1).reverse
  let S3 : G.Walk (cyc j2) (cyc i1) := cycSegWalk hc j2 i1
  have hS1p : S1.IsPath := cycSegWalk_isPath hc j1 a2
  have hS2p : S2.IsPath := (cycSegWalk_isPath hc (cSucc i1) a1).reverse
  have hS3p : S3.IsPath := cycSegWalk_isPath hc j2 i1
  have hC_S1 : ∀ t ∈ S1.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_tail_mem_Cmem hc j1 a2 ht
  have hC_S2 : ∀ t ∈ S2.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_reverse_tail_mem_Cmem hc (cSucc i1) a1 ht
  have hC_S3 : ∀ t ∈ S3.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_tail_mem_Cmem hc j2 i1 ht
  have hv02 : cyc i1 ∉ S1.support.tail := by
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_le hc h_j1_a2_le).mp hmem
    have h0 : pos base i1 = 0 := pos_self base
    omega
  have hv03 : cyc i1 ∉ Hrev.p.support.tail := by
    intro hmem
    have hEq := Hrev.Cmem_of_mem_tail hdisj hmem ⟨i1, rfl⟩
    have hi1a1 : i1 = a1 := hcyc hEq
    exact h_j1i2 (by rw [hj1, ← hi1a1])
  have hv35 : cyc a1 ∉ B2.p.support.tail := by
    intro hmem
    have hEq := arc_Cmem_of_mem_tail B2 ⟨j2, rfl⟩ hmem ⟨a1, rfl⟩
    have hpa : pos base a1 = pos base j2 := by rw [hcyc hEq]
    omega
  have hwrap_i1j2 : pos base i1 < pos base j2 := hwrap3
  have hv36 : cyc a1 ∉ S3.support.tail := by
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_gt hc hwrap_i1j2).mp hmem
    have h0 : pos base i1 = 0 := pos_self base
    omega
  have hd12 : B1.p.support.tail.Disjoint S1.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_S1
    exact start_not_mem_tail hS1p
  have hd13 : B1.p.support.tail.Disjoint Hrev.p.support.tail := by
    apply arc_tail_disjoint_HPath_tail B1 Hrev hdisj
    intro hEq
    have hj1a1 : j1 = a1 := hcyc hEq
    rw [hj1] at hj1a1
    exact cSucc_ne_self hL a1 hj1a1
  have hd14 : B1.p.support.tail.Disjoint S2.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_S2
    intro hmem
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_i2_a1_le).mp hmem
    omega
  have hd15 : B1.p.support.tail.Disjoint B2.p.support.tail :=
    arc_tail_disjoint_arc_of_consec hmax B1 B2 ⟨j1, rfl⟩ ⟨j2, rfl⟩
      (by intro h; exact h_j12 (hcyc h))
  have hd16 : B1.p.support.tail.Disjoint S3.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_S3
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_gt hc hwrap_i1j2).mp hmem
    have h0 : pos base i1 = 0 := pos_self base
    omega
  have hd23 : S1.support.tail.Disjoint Hrev.p.support.tail := by
    rw [List.disjoint_comm]
    apply HPath.tail_disjoint_of_tail_C Hrev hdisj hC_S1
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_le hc h_j1_a2_le).mp hmem
    omega
  have hd24 : S1.support.tail.Disjoint S2.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc j1 a2 hz1
    have h1 := (mem_cycSegWalk_tail_pos_of_le hc h_j1_a2_le).mp hz1
    have h2 := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_i2_a1_le).mp hz2
    omega
  have hd25 : S1.support.tail.Disjoint B2.p.support.tail := by
    rw [List.disjoint_comm]
    apply arc_tail_disjoint_of_tail_C B2 ⟨j2, rfl⟩ hC_S1
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_le hc h_j1_a2_le).mp hmem
    omega
  have hd26 : S1.support.tail.Disjoint S3.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz3
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc j1 a2 hz1
    have h1 := (mem_cycSegWalk_tail_pos_of_le hc h_j1_a2_le).mp hz1
    have h3 := (mem_cycSegWalk_tail_pos_of_gt hc hwrap_i1j2).mp hz3
    have h0 : pos base i1 = 0 := pos_self base
    omega
  have hd34 : Hrev.p.support.tail.Disjoint S2.support.tail := by
    apply HPath.tail_disjoint_of_tail_C Hrev hdisj hC_S2
    exact start_not_mem_tail (cycSegWalk_isPath hc (cSucc i1) a1).reverse
  have hd35 : Hrev.p.support.tail.Disjoint B2.p.support.tail := by
    rw [List.disjoint_comm]
    apply arc_tail_disjoint_HPath_tail B2 Hrev hdisj
    intro hEq
    have hpa : pos base j2 = pos base a1 := by rw [hcyc hEq]
    omega
  have hd36 : Hrev.p.support.tail.Disjoint S3.support.tail :=
    HPath.tail_disjoint_of_tail_C Hrev hdisj hC_S3 hv36
  have hd45 : S2.support.tail.Disjoint B2.p.support.tail := by
    rw [List.disjoint_comm]
    apply arc_tail_disjoint_of_tail_C B2 ⟨j2, rfl⟩ hC_S2
    intro hmem
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_i2_a1_le).mp hmem
    omega
  have hd46 : S2.support.tail.Disjoint S3.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz3
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc (cSucc i1) a1 hz2
    have h2 := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_i2_a1_le).mp hz2
    have h3 := (mem_cycSegWalk_tail_pos_of_gt hc hwrap_i1j2).mp hz3
    have h0 : pos base i1 = 0 := pos_self base
    omega
  have hd56 : B2.p.support.tail.Disjoint S3.support.tail := by
    apply arc_tail_disjoint_of_tail_C B2 ⟨j2, rfl⟩ hC_S3
    exact start_not_mem_tail hS3p
  have hB1len : 1 ≤ B1.p.length :=
    isPath_one_le_length_of_ne B1.isPath (by intro h; exact h_i1j1 (hcyc h).symm)
  have hB2len : 1 ≤ B2.p.length :=
    isPath_one_le_length_of_ne B2.isPath (by
      intro h
      exact h_j2i2 (hcyc h).symm)
  have hHPlen : 2 ≤ HP.p.length := HPath.length_ge_two HP hz_sup hz_na1 hz_na2
  have hHrevlen : 2 ≤ Hrev.p.length := by
    change 2 ≤ HP.p.reverse.length
    rw [Walk.length_reverse]
    exact hHPlen
  have hS1len : S1.length = pos base a2 - pos base j1 :=
    cycSegWalk_length_eq_pos_sub hc h_j1_a2_le
  have hS2len : S2.length = pos base a1 - pos base (cSucc i1) := by
    change (cycSegWalk hc (cSucc i1) a1).reverse.length = _
    rw [Walk.length_reverse]
    exact cycSegWalk_length_eq_pos_sub hc h_i2_a1_le
  have hS3len : S3.length = L - pos base j2 + pos base i1 :=
    cycSegWalk_length_eq_pos_wrap hc hwrap_i1j2
  have hS3pos : 1 ≤ S3.length := by
    have hlt : pos base j2 < L := pos_lt base j2
    have h0 : pos base i1 = 0 := pos_self base
    omega
  have hlen : L < B1.p.length + S1.length + Hrev.p.length + S2.length +
      B2.p.length + S3.length := by
    have h0 : pos base i1 = 0 := pos_self base
    omega
  have hlP : 1 < ((B1.p.append S1).append Hrev.p).length := by
    rw [Walk.length_append, Walk.length_append]
    omega
  have hlQ : 1 < ((S2.append B2.p).append S3).length := by
    rw [Walk.length_append, Walk.length_append]
    omega
  exact false_of_six_pieces hmax B1.p S1 Hrev.p S2 B2.p S3
    B1.isPath hS1p Hrev.isPath hS2p B2.isPath hS3p
    hv02 hv03 hv35 hv36
    hd12 hd13 hd14 hd15 hd16 hd23 hd24 hd25 hd26
    hd34 hd35 hd36 hd45 hd46 hd56 hlP hlQ hlen

/-- **Lemma 2 crossing, U-W case.** An arc to a successor of an attachment
and an arc to a predecessor of an attachment cannot cross in this order. -/
lemma false_cross_UW {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    {i1 i2 j1 j2 a1 a2 : Fin L}
    (hi2 : i2 = cSucc i1)
    (ha1 : AttIdx G cyc H a1) (ha2 : AttIdx G cyc H a2)
    (hj1 : j1 = cSucc a1) (hj2 : j2 = cPred a2)
    (h_i1j1 : j1 ≠ i1) (h_j1i2 : j1 ≠ i2)
    (h_i1j2 : j2 ≠ i1) (h_j2i2 : j2 ≠ i2) (h_j12 : j1 ≠ j2)
    (hcross : fdist i1 j1 < fdist i1 j2)
    (B1 : Arc G cyc H (cyc i1) (cyc j1))
    (B2 : Arc G cyc H (cyc i2) (cyc j2)) : False := by
  subst i2
  have hL : 3 ≤ L := hmax.1.1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let base := i1
  have hpos_i2 : pos base (cSucc i1) = 1 := pos_cSucc_self hL i1
  have hp1_ne0 : pos base j1 ≠ 0 := by
    intro h
    apply h_i1j1
    apply pos_injective base
    rw [h, pos_self]
  have hp1_ne1 : pos base j1 ≠ 1 := by
    intro h
    apply h_j1i2
    apply pos_injective base
    rw [h, hpos_i2]
  have hp2_ne0 : pos base j2 ≠ 0 := by
    intro h
    apply h_i1j2
    apply pos_injective base
    rw [h, pos_self]
  have hp2_ne1 : pos base j2 ≠ 1 := by
    intro h
    apply h_j2i2
    apply pos_injective base
    rw [h, hpos_i2]
  have hp12 : pos base j1 < pos base j2 := by
    simpa [pos, base] using hcross
  have hp1_ge : 2 ≤ pos base j1 := by omega
  have hp2_ge : 2 ≤ pos base j2 := by omega
  have hbase_j1 : base ≠ j1 := by
    intro h
    exact h_i1j1 h.symm
  have ha1_cpred : a1 = cPred j1 := by rw [hj1, cPred_cSucc]
  have ha2_csucc : a2 = cSucc j2 := by rw [hj2, cSucc_cPred]
  have hpos_a1 : pos base a1 = pos base j1 - 1 := by
    rw [ha1_cpred]
    exact pos_cPred_of_ne hbase_j1
  have hpa2_cases : pos base a2 = 0 ∨ pos base a2 = pos base j2 + 1 := by
    by_cases h : a2 = base
    · left
      rw [h, pos_self]
    · right
      have hcsne : cSucc j2 ≠ base := by
        rw [← ha2_csucc]
        exact h
      have hh := pos_cSucc_of_ne hcsne
      rw [ha2_csucc]
      exact hh
  have ha12 : a1 ≠ a2 := by
    intro hEq
    have hp : pos base a1 = pos base a2 := by rw [hEq]
    rw [hpos_a1] at hp
    rcases hpa2_cases with h0 | hs
    · omega
    · omega
  have h_i2_a1_le : pos base (cSucc i1) ≤ pos base a1 := by omega
  obtain ⟨HP, z, hz_sup, hz_na1, hz_na2, hz_H⟩ :=
    exists_HPath hcyc hconn hdisj ha1 ha2 ha12
  let SJ : G.Walk (cyc j1) (cyc j2) := cycSegWalk hc j1 j2
  let S2 : G.Walk (cyc (cSucc i1)) (cyc a1) := cycSegWalk hc (cSucc i1) a1
  let S3 : G.Walk (cyc a2) (cyc i1) := cycSegWalk hc a2 i1
  have hSJp : SJ.IsPath := cycSegWalk_isPath hc j1 j2
  have hS2p : S2.IsPath := cycSegWalk_isPath hc (cSucc i1) a1
  have hS3p : S3.IsPath := cycSegWalk_isPath hc a2 i1
  have hC_SJ : ∀ t ∈ SJ.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_tail_mem_Cmem hc j1 j2 ht
  have hC_S2 : ∀ t ∈ S2.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_tail_mem_Cmem hc (cSucc i1) a1 ht
  have hC_S3 : ∀ t ∈ S3.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_tail_mem_Cmem hc a2 i1 ht
  have hS3_notmem : ∀ t : Fin L, 1 ≤ pos base t → pos base t ≤ pos base j2 →
      cyc t ∉ S3.support.tail := by
    intro t ht1 htp2 hmem
    by_cases hz : pos base a2 = 0
    · have ha2base : a2 = base := pos_injective base (by rw [hz, pos_self])
      have hmem' := (mem_cycSegWalk_tail_iff hc (u := a2) (v := i1) (t := t)).mp hmem
      have hfdv : fdist a2 i1 = 0 := by
        rw [ha2base]
        exact fdist_eq_zero_iff.mpr rfl
      have hfd := hmem'.1
      rw [hfdv] at hfd
      have hfd0 : fdist a2 t = 0 := by omega
      have hta : t = a2 := (fdist_eq_zero_iff.mp hfd0).symm
      have hpos0 : pos base t = 0 := by rw [hta, hz]
      omega
    · have hpa2 : pos base a2 = pos base j2 + 1 := by
        rcases hpa2_cases with h0 | hs
        · exact absurd h0 hz
        · exact hs
      have h0 : pos base i1 = 0 := pos_self base
      have hwrap : pos base i1 < pos base a2 := by omega
      have h := (mem_cycSegWalk_tail_pos_of_gt hc hwrap).mp hmem
      omega
  have hx2_ne_a2 : cyc (cSucc i1) ≠ cyc a2 := by
    intro hEq
    have h1 : cSucc i1 = a2 := hcyc hEq
    rw [ha2_csucc] at h1
    have h2 : i1 = j2 := cSucc_injective h1
    exact h_i1j2 h2.symm
  have hv02 : cyc i1 ∉ SJ.support.tail := by
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_le hc (le_of_lt hp12)).mp hmem
    have h0 : pos base i1 = 0 := pos_self base
    omega
  have hv03 : cyc i1 ∉ B2.p.reverse.support.tail := by
    intro hmem
    have hEq := arc_reverse_Cmem_of_mem_tail B2 ⟨cSucc i1, rfl⟩ hmem ⟨i1, rfl⟩
    have h1 : i1 = cSucc i1 := hcyc hEq
    exact cSucc_ne_self hL i1 h1.symm
  have hv35 : cyc (cSucc i1) ∉ HP.p.support.tail := by
    intro hmem
    have hEq := HP.Cmem_of_mem_tail hdisj hmem ⟨cSucc i1, rfl⟩
    exact hx2_ne_a2 hEq
  have hv36 : cyc (cSucc i1) ∉ S3.support.tail :=
    hS3_notmem (cSucc i1) (by omega) (by omega)
  have hd12 : B1.p.support.tail.Disjoint SJ.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_SJ
    exact start_not_mem_tail hSJp
  have hd13 : B1.p.support.tail.Disjoint B2.p.reverse.support.tail :=
    arc_tail_disjoint_reverse_arc_of_consec hmax B1 B2 ⟨j1, rfl⟩ ⟨j2, rfl⟩
      (by intro h; exact h_j1i2 (hcyc h))
  have hd14 : B1.p.support.tail.Disjoint S2.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_S2
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_le hc h_i2_a1_le).mp hmem
    omega
  have hd15 : B1.p.support.tail.Disjoint HP.p.support.tail := by
    apply arc_tail_disjoint_HPath_tail B1 HP hdisj
    intro hEq
    have hp : pos base j1 = pos base a2 := by rw [hcyc hEq]
    rcases hpa2_cases with h0 | hs <;> omega
  have hd16 : B1.p.support.tail.Disjoint S3.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_S3
    exact hS3_notmem j1 (by omega) (le_of_lt hp12)
  have hx2_not_SJ : cyc (cSucc i1) ∉ SJ.support.tail := by
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_le hc (le_of_lt hp12)).mp hmem
    omega
  have hd23 : SJ.support.tail.Disjoint B2.p.reverse.support.tail := by
    rw [List.disjoint_comm]
    apply arc_reverse_tail_disjoint_of_tail_C B2 ⟨cSucc i1, rfl⟩ hC_SJ hx2_not_SJ
  have hd24 : SJ.support.tail.Disjoint S2.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc j1 j2 hz1
    have h1 := (mem_cycSegWalk_tail_pos_of_le hc (le_of_lt hp12)).mp hz1
    have h2 := (mem_cycSegWalk_tail_pos_of_le hc h_i2_a1_le).mp hz2
    omega
  have hd25 : SJ.support.tail.Disjoint HP.p.support.tail := by
    rw [List.disjoint_comm]
    apply HPath.tail_disjoint_of_tail_C HP hdisj hC_SJ
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_le hc (le_of_lt hp12)).mp hmem
    rcases hpa2_cases with h0 | hs <;> omega
  have hd26 : SJ.support.tail.Disjoint S3.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz3
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc j1 j2 hz1
    have h := (mem_cycSegWalk_tail_pos_of_le hc (le_of_lt hp12)).mp hz1
    exact hS3_notmem t (by omega) (by omega) hz3
  have hx2_not_S2 : cyc (cSucc i1) ∉ S2.support.tail := by
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_le hc h_i2_a1_le).mp hmem
    omega
  have hd34 : B2.p.reverse.support.tail.Disjoint S2.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B2 ⟨cSucc i1, rfl⟩ hC_S2 hx2_not_S2
  have hd35 : B2.p.reverse.support.tail.Disjoint HP.p.support.tail :=
    arc_reverse_tail_disjoint_HPath_tail B2 HP hdisj ⟨cSucc i1, rfl⟩ hx2_ne_a2
  have hd36 : B2.p.reverse.support.tail.Disjoint S3.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B2 ⟨cSucc i1, rfl⟩ hC_S3 hv36
  have hd45 : S2.support.tail.Disjoint HP.p.support.tail := by
    rw [List.disjoint_comm]
    apply HPath.tail_disjoint_of_tail_C HP hdisj hC_S2
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_le hc h_i2_a1_le).mp hmem
    rcases hpa2_cases with h0 | hs <;> omega
  have hd46 : S2.support.tail.Disjoint S3.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz3
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc (cSucc i1) a1 hz2
    have h := (mem_cycSegWalk_tail_pos_of_le hc h_i2_a1_le).mp hz2
    exact hS3_notmem t (by omega) (by omega) hz3
  have hd56 : HP.p.support.tail.Disjoint S3.support.tail :=
    HPath.tail_disjoint_of_tail_C HP hdisj hC_S3 (start_not_mem_tail hS3p)
  have hB1len : 1 ≤ B1.p.length :=
    isPath_one_le_length_of_ne B1.isPath (by intro h; exact h_i1j1 (hcyc h).symm)
  have hB2len : 1 ≤ B2.p.length :=
    isPath_one_le_length_of_ne B2.isPath (by
      intro h
      exact h_j2i2 (hcyc h).symm)
  have hHPlen : 2 ≤ HP.p.length := HPath.length_ge_two HP hz_sup hz_na1 hz_na2
  have hSJlen : SJ.length = pos base j2 - pos base j1 :=
    cycSegWalk_length_eq_pos_sub hc (le_of_lt hp12)
  have hS2len : S2.length = pos base a1 - pos base (cSucc i1) :=
    cycSegWalk_length_eq_pos_sub hc h_i2_a1_le
  have hS3len : S3.length = L - pos base j2 - 1 := by
    change (cycSegWalk hc a2 i1).length = _
    by_cases hz : pos base a2 = 0
    · have ha2base : a2 = base := pos_injective base (by rw [hz, pos_self])
      have hfd : fdist a2 i1 = 0 := by
        rw [ha2base]
        exact fdist_eq_zero_iff.mpr rfl
      rw [cycSegWalk_length, hfd]
      have hcs : cSucc j2 = base := by rw [← ha2_csucc]; exact ha2base
      have hp2L := pos_eq_pred_of_cSucc_eq_base hL hcs
      omega
    · have hpa2 : pos base a2 = pos base j2 + 1 := by
        rcases hpa2_cases with h0 | hs
        · exact absurd h0 hz
        · exact hs
      have h0 : pos base i1 = 0 := pos_self base
      have hwrap : pos base i1 < pos base a2 := by omega
      rw [cycSegWalk_length_eq_pos_wrap hc hwrap]
      omega
  have hlen : L < B1.p.length + SJ.length + B2.p.reverse.length + S2.length +
      HP.p.length + S3.length := by
    have h0 : pos base i1 = 0 := pos_self base
    rw [hSJlen, hS2len, hS3len, Walk.length_reverse]
    omega
  have hlP : 1 < ((B1.p.append SJ).append B2.p.reverse).length := by
    rw [Walk.length_append, Walk.length_append, Walk.length_reverse]
    omega
  have hlQ : 1 < ((S2.append HP.p).append S3).length := by
    rw [Walk.length_append, Walk.length_append]
    omega
  exact false_of_six_pieces hmax B1.p SJ B2.p.reverse S2 HP.p S3
    B1.isPath hSJp B2.isPath.reverse hS2p HP.isPath hS3p
    hv02 hv03 hv35 hv36
    hd12 hd13 hd14 hd15 hd16 hd23 hd24 hd25 hd26
    hd34 hd35 hd36 hd45 hd46 hd56 hlP hlQ hlen

/-- **Lemma 2 crossing, W-U case.** An arc to a predecessor of an attachment
and an arc to a successor of an attachment cannot cross in the opposite order. -/
lemma false_cross_WU {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    {i1 i2 j1 j2 a1 a2 : Fin L}
    (hi2 : i2 = cSucc i1)
    (ha1 : AttIdx G cyc H a1) (ha2 : AttIdx G cyc H a2)
    (hj1 : j1 = cPred a1) (hj2 : j2 = cSucc a2)
    (h_i1j1 : j1 ≠ i1) (h_j1i2 : j1 ≠ i2)
    (h_i1j2 : j2 ≠ i1) (h_j2i2 : j2 ≠ i2) (h_j12 : j1 ≠ j2)
    (hcross : fdist i1 j2 < fdist i1 j1)
    (B1 : Arc G cyc H (cyc i1) (cyc j1))
    (B2 : Arc G cyc H (cyc i2) (cyc j2)) : False := by
  subst i2
  have hL : 3 ≤ L := hmax.1.1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let base := i1
  have hpos_i2 : pos base (cSucc i1) = 1 := pos_cSucc_self hL i1
  have hp1_ne0 : pos base j1 ≠ 0 := by
    intro h
    apply h_i1j1
    apply pos_injective base
    rw [h, pos_self]
  have hp1_ne1 : pos base j1 ≠ 1 := by
    intro h
    apply h_j1i2
    apply pos_injective base
    rw [h, hpos_i2]
  have hp2_ne0 : pos base j2 ≠ 0 := by
    intro h
    apply h_i1j2
    apply pos_injective base
    rw [h, pos_self]
  have hp2_ne1 : pos base j2 ≠ 1 := by
    intro h
    apply h_j2i2
    apply pos_injective base
    rw [h, hpos_i2]
  have hp21 : pos base j2 < pos base j1 := by
    simpa [pos, base] using hcross
  have hp1_lt : pos base j1 < L := pos_lt base j1
  have hp2_lt : pos base j2 < L := pos_lt base j2
  have hp1_ge : 2 ≤ pos base j1 := by omega
  have hp2_ge : 2 ≤ pos base j2 := by omega
  have hbase_j1 : base ≠ j1 := by
    intro h
    exact h_i1j1 h.symm
  have hbase_j2 : base ≠ j2 := by
    intro h
    exact h_i1j2 h.symm
  have ha1_csucc : a1 = cSucc j1 := by rw [hj1, cSucc_cPred]
  have ha2_cpred : a2 = cPred j2 := by rw [hj2, cPred_cSucc]
  have hpos_a2 : pos base a2 = pos base j2 - 1 := by
    rw [ha2_cpred]
    exact pos_cPred_of_ne hbase_j2
  have hpa1_cases : pos base a1 = 0 ∨ pos base a1 = pos base j1 + 1 := by
    by_cases h : a1 = base
    · left
      rw [h, pos_self]
    · right
      have hcsne : cSucc j1 ≠ base := by
        rw [← ha1_csucc]
        exact h
      have hh := pos_cSucc_of_ne hcsne
      rw [ha1_csucc]
      exact hh
  have ha12 : a2 ≠ a1 := by
    intro hEq
    have hp : pos base a2 = pos base a1 := by rw [hEq]
    rw [hpos_a2] at hp
    rcases hpa1_cases with h0 | hs
    · omega
    · omega
  have h_i2_a2_le : pos base (cSucc i1) ≤ pos base a2 := by omega
  obtain ⟨HP, z, hz_sup, hz_na1, hz_na2, hz_H⟩ :=
    exists_HPath hcyc hconn hdisj ha2 ha1 ha12
  let SJ : G.Walk (cyc j1) (cyc j2) := (cycSegWalk hc j2 j1).reverse
  let S2 : G.Walk (cyc (cSucc i1)) (cyc a2) := cycSegWalk hc (cSucc i1) a2
  let S3 : G.Walk (cyc a1) (cyc i1) := cycSegWalk hc a1 i1
  have hSJp : SJ.IsPath := (cycSegWalk_isPath hc j2 j1).reverse
  have hS2p : S2.IsPath := cycSegWalk_isPath hc (cSucc i1) a2
  have hS3p : S3.IsPath := cycSegWalk_isPath hc a1 i1
  have hC_SJ : ∀ t ∈ SJ.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_reverse_tail_mem_Cmem hc j2 j1 ht
  have hC_S2 : ∀ t ∈ S2.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_tail_mem_Cmem hc (cSucc i1) a2 ht
  have hC_S3 : ∀ t ∈ S3.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_tail_mem_Cmem hc a1 i1 ht
  have hS3_notmem : ∀ t : Fin L, 1 ≤ pos base t → pos base t ≤ pos base j1 →
      cyc t ∉ S3.support.tail := by
    intro t ht1 htp1 hmem
    by_cases hz : pos base a1 = 0
    · have ha1base : a1 = base := pos_injective base (by rw [hz, pos_self])
      have hmem' := (mem_cycSegWalk_tail_iff hc (u := a1) (v := i1) (t := t)).mp hmem
      have hfdv : fdist a1 i1 = 0 := by
        rw [ha1base]
        exact fdist_eq_zero_iff.mpr rfl
      have hfd := hmem'.1
      rw [hfdv] at hfd
      have hfd0 : fdist a1 t = 0 := by omega
      have hta : t = a1 := (fdist_eq_zero_iff.mp hfd0).symm
      have hpos0 : pos base t = 0 := by rw [hta, hz]
      omega
    · have hpa1 : pos base a1 = pos base j1 + 1 := by
        rcases hpa1_cases with h0 | hs
        · exact absurd h0 hz
        · exact hs
      have h0 : pos base i1 = 0 := pos_self base
      have hwrap : pos base i1 < pos base a1 := by omega
      have h := (mem_cycSegWalk_tail_pos_of_gt hc hwrap).mp hmem
      omega
  have hx2_ne_a1 : cyc (cSucc i1) ≠ cyc a1 := by
    intro hEq
    have h1 : cSucc i1 = a1 := hcyc hEq
    rw [ha1_csucc] at h1
    have h2 : i1 = j1 := cSucc_injective h1
    exact h_i1j1 h2.symm
  have hv02 : cyc i1 ∉ SJ.support.tail := by
    intro hmem
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc hp21.le).mp hmem
    have h0 : pos base i1 = 0 := pos_self base
    omega
  have hv03 : cyc i1 ∉ B2.p.reverse.support.tail := by
    intro hmem
    have hEq := arc_reverse_Cmem_of_mem_tail B2 ⟨cSucc i1, rfl⟩ hmem ⟨i1, rfl⟩
    have h1 : i1 = cSucc i1 := hcyc hEq
    exact cSucc_ne_self hL i1 h1.symm
  have hv35 : cyc (cSucc i1) ∉ HP.p.support.tail := by
    intro hmem
    have hEq := HP.Cmem_of_mem_tail hdisj hmem ⟨cSucc i1, rfl⟩
    exact hx2_ne_a1 hEq
  have hv36 : cyc (cSucc i1) ∉ S3.support.tail :=
    hS3_notmem (cSucc i1) (by omega) (by omega)
  have hd12 : B1.p.support.tail.Disjoint SJ.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_SJ
    exact start_not_mem_tail hSJp
  have hd13 : B1.p.support.tail.Disjoint B2.p.reverse.support.tail :=
    arc_tail_disjoint_reverse_arc_of_consec hmax B1 B2 ⟨j1, rfl⟩ ⟨j2, rfl⟩
      (by intro h; exact h_j1i2 (hcyc h))
  have hd14 : B1.p.support.tail.Disjoint S2.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_S2
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_le hc h_i2_a2_le).mp hmem
    omega
  have hd15 : B1.p.support.tail.Disjoint HP.p.support.tail := by
    apply arc_tail_disjoint_HPath_tail B1 HP hdisj
    intro hEq
    have hj1a1 : j1 = a1 := hcyc hEq
    rw [ha1_csucc] at hj1a1
    exact cSucc_ne_self hL j1 hj1a1.symm
  have hd16 : B1.p.support.tail.Disjoint S3.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_S3
    exact hS3_notmem j1 (by omega) (le_refl _)
  have hx2_not_SJ : cyc (cSucc i1) ∉ SJ.support.tail := by
    intro hmem
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc hp21.le).mp hmem
    omega
  have hd23 : SJ.support.tail.Disjoint B2.p.reverse.support.tail := by
    rw [List.disjoint_comm]
    apply arc_reverse_tail_disjoint_of_tail_C B2 ⟨cSucc i1, rfl⟩ hC_SJ hx2_not_SJ
  have hd24 : SJ.support.tail.Disjoint S2.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc j2 j1 hz1
    have h1 := (mem_cycSegWalk_reverse_tail_pos_of_le hc hp21.le).mp hz1
    have h2 := (mem_cycSegWalk_tail_pos_of_le hc h_i2_a2_le).mp hz2
    omega
  have hd25 : SJ.support.tail.Disjoint HP.p.support.tail := by
    rw [List.disjoint_comm]
    apply HPath.tail_disjoint_of_tail_C HP hdisj hC_SJ
    intro hmem
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc hp21.le).mp hmem
    rcases hpa1_cases with h0 | hs <;> omega
  have hd26 : SJ.support.tail.Disjoint S3.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz3
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc j2 j1 hz1
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc hp21.le).mp hz1
    exact hS3_notmem t (by omega) (by omega) hz3
  have hd34 : B2.p.reverse.support.tail.Disjoint S2.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B2 ⟨cSucc i1, rfl⟩ hC_S2
      (start_not_mem_tail hS2p)
  have hd35 : B2.p.reverse.support.tail.Disjoint HP.p.support.tail :=
    arc_reverse_tail_disjoint_HPath_tail B2 HP hdisj ⟨cSucc i1, rfl⟩ hx2_ne_a1
  have hd36 : B2.p.reverse.support.tail.Disjoint S3.support.tail :=
    arc_reverse_tail_disjoint_of_tail_C B2 ⟨cSucc i1, rfl⟩ hC_S3 hv36
  have hd45 : S2.support.tail.Disjoint HP.p.support.tail := by
    rw [List.disjoint_comm]
    apply HPath.tail_disjoint_of_tail_C HP hdisj hC_S2
    intro hmem
    have h := (mem_cycSegWalk_tail_pos_of_le hc h_i2_a2_le).mp hmem
    rcases hpa1_cases with h0 | hs <;> omega
  have hd46 : S2.support.tail.Disjoint S3.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz3
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc (cSucc i1) a2 hz2
    have h := (mem_cycSegWalk_tail_pos_of_le hc h_i2_a2_le).mp hz2
    exact hS3_notmem t (by omega) (by omega) hz3
  have hd56 : HP.p.support.tail.Disjoint S3.support.tail :=
    HPath.tail_disjoint_of_tail_C HP hdisj hC_S3 (start_not_mem_tail hS3p)
  have hB1len : 1 ≤ B1.p.length :=
    isPath_one_le_length_of_ne B1.isPath (by intro h; exact h_i1j1 (hcyc h).symm)
  have hB2len : 1 ≤ B2.p.length :=
    isPath_one_le_length_of_ne B2.isPath (by
      intro h
      exact h_j2i2 (hcyc h).symm)
  have hHPlen : 2 ≤ HP.p.length := HPath.length_ge_two HP hz_sup hz_na1 hz_na2
  have hSJlen : SJ.length = pos base j1 - pos base j2 := by
    change (cycSegWalk hc j2 j1).reverse.length = _
    rw [Walk.length_reverse]
    exact cycSegWalk_length_eq_pos_sub hc hp21.le
  have hS2len : S2.length = pos base a2 - pos base (cSucc i1) :=
    cycSegWalk_length_eq_pos_sub hc h_i2_a2_le
  have hS3len : S3.length = L - pos base j1 - 1 := by
    change (cycSegWalk hc a1 i1).length = _
    by_cases hz : pos base a1 = 0
    · have ha1base : a1 = base := pos_injective base (by rw [hz, pos_self])
      have hfd : fdist a1 i1 = 0 := by
        rw [ha1base]
        exact fdist_eq_zero_iff.mpr rfl
      rw [cycSegWalk_length, hfd]
      have hcs : cSucc j1 = base := by rw [← ha1_csucc]; exact ha1base
      have hp1L := pos_eq_pred_of_cSucc_eq_base hL hcs
      omega
    · have hpa1 : pos base a1 = pos base j1 + 1 := by
        rcases hpa1_cases with h0 | hs
        · exact absurd h0 hz
        · exact hs
      have h0 : pos base i1 = 0 := pos_self base
      have hwrap : pos base i1 < pos base a1 := by omega
      rw [cycSegWalk_length_eq_pos_wrap hc hwrap]
      omega
  have hsum : (pos base j1 - pos base j2) +
      (pos base a2 - pos base (cSucc i1)) +
      (L - pos base j1 - 1) = L - 3 := by
    rw [hpos_a2, hpos_i2]
    omega
  have hrev : B2.p.reverse.length = B2.p.length := Walk.length_reverse B2.p
  have hlen : L < B1.p.length + SJ.length + B2.p.reverse.length + S2.length +
      HP.p.length + S3.length := by
    rw [hSJlen, hS2len, hS3len, hrev]
    omega
  have hlP : 1 < ((B1.p.append SJ).append B2.p.reverse).length := by
    rw [Walk.length_append, Walk.length_append, hrev]
    omega
  have hlQ : 1 < ((S2.append HP.p).append S3).length := by
    rw [Walk.length_append, Walk.length_append]
    omega
  exact false_of_six_pieces hmax B1.p SJ B2.p.reverse S2 HP.p S3
    B1.isPath hSJp B2.isPath.reverse hS2p HP.isPath hS3p
    hv02 hv03 hv35 hv36
    hd12 hd13 hd14 hd15 hd16 hd23 hd24 hd25 hd26
    hd34 hd35 hd36 hd45 hd46 hd56 hlP hlQ hlen

/-- **Lemma 2 crossing, W-W case.** Two arcs to predecessors of attachments
cannot cross in the order `x₁, x₂, y₁, y₂`. -/
lemma false_cross_WW {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    {i1 i2 j1 j2 a1 a2 : Fin L}
    (hi2 : i2 = cSucc i1)
    (ha1 : AttIdx G cyc H a1) (ha2 : AttIdx G cyc H a2)
    (hj1 : j1 = cPred a1) (hj2 : j2 = cPred a2)
    (h_i1j1 : j1 ≠ i1) (h_j1i2 : j1 ≠ i2)
    (h_i1j2 : j2 ≠ i1) (h_j2i2 : j2 ≠ i2) (h_j12 : j1 ≠ j2)
    (hcross : fdist i1 j1 < fdist i1 j2)
    (B1 : Arc G cyc H (cyc i1) (cyc j1))
    (B2 : Arc G cyc H (cyc i2) (cyc j2)) : False := by
  subst i2
  have hL : 3 ≤ L := hmax.1.1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let base := i1
  have hpos_i2 : pos base (cSucc i1) = 1 := pos_cSucc_self hL i1
  have hp1_ne0 : pos base j1 ≠ 0 := by
    intro h
    apply h_i1j1
    apply pos_injective base
    rw [h, pos_self]
  have hp1_ne1 : pos base j1 ≠ 1 := by
    intro h
    apply h_j1i2
    apply pos_injective base
    rw [h, hpos_i2]
  have hp2_ne0 : pos base j2 ≠ 0 := by
    intro h
    apply h_i1j2
    apply pos_injective base
    rw [h, pos_self]
  have hp2_ne1 : pos base j2 ≠ 1 := by
    intro h
    apply h_j2i2
    apply pos_injective base
    rw [h, hpos_i2]
  have hp12 : pos base j1 < pos base j2 := by
    simpa [pos, base] using hcross
  have hp1_lt : pos base j1 < L := pos_lt base j1
  have hp2_lt : pos base j2 < L := pos_lt base j2
  have hp1_ge : 2 ≤ pos base j1 := by omega
  have hp2_ge : 2 ≤ pos base j2 := by omega
  have hbase_j1 : base ≠ j1 := by
    intro h
    exact h_i1j1 h.symm
  have hbase_j2 : base ≠ j2 := by
    intro h
    exact h_i1j2 h.symm
  have ha1_csucc : a1 = cSucc j1 := by rw [hj1, cSucc_cPred]
  have ha2_csucc : a2 = cSucc j2 := by rw [hj2, cSucc_cPred]
  have hcs1ne : cSucc j1 ≠ base := by
    intro hcs
    have hp1L := pos_eq_pred_of_cSucc_eq_base hL hcs
    omega
  have hpos_a1 : pos base a1 = pos base j1 + 1 := by
    rw [ha1_csucc]
    exact pos_cSucc_of_ne hcs1ne
  have hpa2_cases : pos base a2 = 0 ∨ pos base a2 = pos base j2 + 1 := by
    by_cases h : a2 = base
    · left
      rw [h, pos_self]
    · right
      have hcsne : cSucc j2 ≠ base := by
        rw [← ha2_csucc]
        exact h
      have hh := pos_cSucc_of_ne hcsne
      rw [ha2_csucc]
      exact hh
  have hpos_cSucc_j1 : pos base (cSucc j1) = pos base j1 + 1 := by
    rw [← ha1_csucc]
    exact hpos_a1
  have hp2_ne_p1succ : pos base j2 ≠ pos base j1 + 1 := by
    intro he
    have hj2eq : j2 = cSucc j1 :=
      pos_injective base (by rw [he, hpos_cSucc_j1])
    have ha2eq : a2 = cSucc a1 := by
      rw [ha2_csucc, hj2eq, ← ha1_csucc]
    have hcon : AttIdx G cyc H (cSucc a1) := by
      rw [← ha2eq]
      exact ha2
    exact false_of_att_consec hmax hconn hdisj ha1 hcon
  have hp2_ge_succ : pos base j1 + 2 ≤ pos base j2 := by omega
  have h_a1_lt_p2 : pos base a1 < pos base j2 := by omega
  have h_a1_le_p2 : pos base a1 ≤ pos base j2 := le_of_lt h_a1_lt_p2
  have h_i2_le_j1 : pos base (cSucc i1) ≤ pos base j1 := by omega
  have ha12 : a1 ≠ a2 := by
    intro hEq
    have hp : pos base a1 = pos base a2 := by rw [hEq]
    rw [hpos_a1] at hp
    rcases hpa2_cases with h0 | hs <;> omega
  obtain ⟨HP, z, hz_sup, hz_na1, hz_na2, hz_H⟩ :=
    exists_HPath hcyc hconn hdisj ha1 ha2 ha12
  let S1 : G.Walk (cyc j1) (cyc (cSucc i1)) :=
    (cycSegWalk hc (cSucc i1) j1).reverse
  let S2 : G.Walk (cyc j2) (cyc a1) := (cycSegWalk hc a1 j2).reverse
  let S3 : G.Walk (cyc a2) (cyc i1) := cycSegWalk hc a2 i1
  have hS1p : S1.IsPath := (cycSegWalk_isPath hc (cSucc i1) j1).reverse
  have hS2p : S2.IsPath := (cycSegWalk_isPath hc a1 j2).reverse
  have hS3p : S3.IsPath := cycSegWalk_isPath hc a2 i1
  have hC_S1 : ∀ t ∈ S1.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_reverse_tail_mem_Cmem hc (cSucc i1) j1 ht
  have hC_S2 : ∀ t ∈ S2.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_reverse_tail_mem_Cmem hc a1 j2 ht
  have hC_S3 : ∀ t ∈ S3.support.tail, Cmem cyc t :=
    fun t ht => cycSegWalk_tail_mem_Cmem hc a2 i1 ht
  have hS3_notmem : ∀ t : Fin L, 1 ≤ pos base t → pos base t ≤ pos base j2 →
      cyc t ∉ S3.support.tail := by
    intro t ht1 ht hmem
    by_cases hz : pos base a2 = 0
    · have ha2base : a2 = base := pos_injective base (by rw [hz, pos_self])
      have hmem' := (mem_cycSegWalk_tail_iff hc (u := a2) (v := i1) (t := t)).mp hmem
      have hfdv : fdist a2 i1 = 0 := by
        rw [ha2base]
        exact fdist_eq_zero_iff.mpr rfl
      have hfd := hmem'.1
      rw [hfdv] at hfd
      have hfd0 : fdist a2 t = 0 := by omega
      have hta : t = a2 := (fdist_eq_zero_iff.mp hfd0).symm
      have hpt0 : pos base t = 0 := by rw [hta, hz]
      omega
    · have hpa2 : pos base a2 = pos base j2 + 1 := by
        rcases hpa2_cases with h0 | hs
        · exact absurd h0 hz
        · exact hs
      have h0 : pos base i1 = 0 := pos_self base
      have hwrap : pos base i1 < pos base a2 := by omega
      have h := (mem_cycSegWalk_tail_pos_of_gt hc hwrap).mp hmem
      omega
  have hv02 : cyc i1 ∉ S1.support.tail := by
    intro hmem
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_i2_le_j1).mp hmem
    have h0 : pos base i1 = 0 := pos_self base
    omega
  have hv03 : cyc i1 ∉ B2.p.support.tail := by
    intro hmem
    have hEq := arc_Cmem_of_mem_tail B2 ⟨j2, rfl⟩ hmem ⟨i1, rfl⟩
    have h1 : i1 = j2 := hcyc hEq
    exact h_i1j2 h1.symm
  have hv35 : cyc j2 ∉ HP.p.support.tail := by
    intro hmem
    have hEq := HP.Cmem_of_mem_tail hdisj hmem ⟨j2, rfl⟩
    have h1 : j2 = a2 := hcyc hEq
    rw [ha2_csucc] at h1
    exact cSucc_ne_self hL j2 h1.symm
  have hv36 : cyc j2 ∉ S3.support.tail := hS3_notmem j2 (by omega) le_rfl
  have hd12 : B1.p.support.tail.Disjoint S1.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_S1
    exact start_not_mem_tail hS1p
  have hd13 : B1.p.support.tail.Disjoint B2.p.support.tail :=
    arc_tail_disjoint_arc_of_consec hmax B1 B2 ⟨j1, rfl⟩ ⟨j2, rfl⟩
      (by intro h; exact h_j12 (hcyc h))
  have hd14 : B1.p.support.tail.Disjoint S2.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_S2
    intro hmem
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_a1_le_p2).mp hmem
    omega
  have hd15 : B1.p.support.tail.Disjoint HP.p.support.tail := by
    apply arc_tail_disjoint_HPath_tail B1 HP hdisj
    intro hEq
    have hp : pos base j1 = pos base a2 := by rw [hcyc hEq]
    rcases hpa2_cases with h0 | hs <;> omega
  have hd16 : B1.p.support.tail.Disjoint S3.support.tail := by
    apply arc_tail_disjoint_of_tail_C B1 ⟨j1, rfl⟩ hC_S3
    exact hS3_notmem j1 (by omega) (le_of_lt hp12)
  have hd23 : S1.support.tail.Disjoint B2.p.support.tail := by
    rw [List.disjoint_comm]
    apply arc_tail_disjoint_of_tail_C B2 ⟨j2, rfl⟩ hC_S1
    intro hmem
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_i2_le_j1).mp hmem
    omega
  have hd24 : S1.support.tail.Disjoint S2.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc (cSucc i1) j1 hz1
    have h1 := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_i2_le_j1).mp hz1
    have h2 := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_a1_le_p2).mp hz2
    omega
  have hd25 : S1.support.tail.Disjoint HP.p.support.tail := by
    rw [List.disjoint_comm]
    apply HPath.tail_disjoint_of_tail_C HP hdisj hC_S1
    intro hmem
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_i2_le_j1).mp hmem
    rcases hpa2_cases with h0 | hs <;> omega
  have hd26 : S1.support.tail.Disjoint S3.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz3
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc (cSucc i1) j1 hz1
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_i2_le_j1).mp hz1
    exact hS3_notmem t (by omega) (by omega) hz3
  have hd34 : B2.p.support.tail.Disjoint S2.support.tail := by
    apply arc_tail_disjoint_of_tail_C B2 ⟨j2, rfl⟩ hC_S2
    exact start_not_mem_tail hS2p
  have hd35 : B2.p.support.tail.Disjoint HP.p.support.tail := by
    apply arc_tail_disjoint_HPath_tail B2 HP hdisj
    intro hEq
    have h1 : j2 = a2 := hcyc hEq
    rw [ha2_csucc] at h1
    exact cSucc_ne_self hL j2 h1.symm
  have hd36 : B2.p.support.tail.Disjoint S3.support.tail := by
    apply arc_tail_disjoint_of_tail_C B2 ⟨j2, rfl⟩ hC_S3
    exact hS3_notmem j2 (by omega) le_rfl
  have hd45 : S2.support.tail.Disjoint HP.p.support.tail := by
    rw [List.disjoint_comm]
    apply HPath.tail_disjoint_of_tail_C HP hdisj hC_S2
    intro hmem
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_a1_le_p2).mp hmem
    rcases hpa2_cases with h0 | hs <;> omega
  have hd46 : S2.support.tail.Disjoint S3.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz3
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc a1 j2 hz2
    have h := (mem_cycSegWalk_reverse_tail_pos_of_le hc h_a1_le_p2).mp hz2
    exact hS3_notmem t (by omega) (by omega) hz3
  have hd56 : HP.p.support.tail.Disjoint S3.support.tail :=
    HPath.tail_disjoint_of_tail_C HP hdisj hC_S3 (start_not_mem_tail hS3p)
  have hB1len : 1 ≤ B1.p.length :=
    isPath_one_le_length_of_ne B1.isPath (by intro h; exact h_i1j1 (hcyc h).symm)
  have hB2len : 1 ≤ B2.p.length :=
    isPath_one_le_length_of_ne B2.isPath (by
      intro h
      exact h_j2i2 (hcyc h).symm)
  have hHPlen : 2 ≤ HP.p.length := HPath.length_ge_two HP hz_sup hz_na1 hz_na2
  have hS1len : S1.length = pos base j1 - pos base (cSucc i1) := by
    change (cycSegWalk hc (cSucc i1) j1).reverse.length = _
    rw [Walk.length_reverse]
    exact cycSegWalk_length_eq_pos_sub hc h_i2_le_j1
  have hS2len : S2.length = pos base j2 - pos base a1 := by
    change (cycSegWalk hc a1 j2).reverse.length = _
    rw [Walk.length_reverse]
    exact cycSegWalk_length_eq_pos_sub hc h_a1_le_p2
  have hS3len : S3.length = L - pos base j2 - 1 := by
    change (cycSegWalk hc a2 i1).length = _
    by_cases hz : pos base a2 = 0
    · have ha2base : a2 = base := pos_injective base (by rw [hz, pos_self])
      have hfd : fdist a2 i1 = 0 := by
        rw [ha2base]
        exact fdist_eq_zero_iff.mpr rfl
      rw [cycSegWalk_length, hfd]
      have hcs : cSucc j2 = base := by rw [← ha2_csucc]; exact ha2base
      have hp2L := pos_eq_pred_of_cSucc_eq_base hL hcs
      omega
    · have hpa2 : pos base a2 = pos base j2 + 1 := by
        rcases hpa2_cases with h0 | hs
        · exact absurd h0 hz
        · exact hs
      have h0 : pos base i1 = 0 := pos_self base
      have hwrap : pos base i1 < pos base a2 := by omega
      rw [cycSegWalk_length_eq_pos_wrap hc hwrap]
      omega
  have hlen : L < B1.p.length + S1.length + B2.p.length + S2.length +
      HP.p.length + S3.length := by
    rw [hS1len, hS2len, hS3len]
    omega
  have hlP : 1 < ((B1.p.append S1).append B2.p).length := by
    rw [Walk.length_append, Walk.length_append]
    omega
  have hlQ : 1 < ((S2.append HP.p).append S3).length := by
    rw [Walk.length_append, Walk.length_append]
    omega
  exact false_of_six_pieces hmax B1.p S1 B2.p S2 HP.p S3
    B1.isPath hS1p B2.isPath hS2p HP.isPath hS3p
    hv02 hv03 hv35 hv36
    hd12 hd13 hd14 hd15 hd16 hd23 hd24 hd25 hd26
    hd34 hd35 hd36 hd45 hd46 hd56 hlP hlQ hlen

/-! ## Cyclic-order wrappers for Lemma 2 -/

/-- A vertex `t` distinct from `base` and from the successor of `base` has
cyclic position at least `2`. -/
lemma pos_ge_two_of_ne {L : ℕ} (hL : 3 ≤ L) {base t : Fin L}
    (h0 : t ≠ base) (h1 : t ≠ cSucc base) : 2 ≤ pos base t := by
  have hn0 : pos base t ≠ 0 := by
    intro h
    apply h0
    apply pos_injective base
    rw [h, pos_self]
  have hn1 : pos base t ≠ 1 := by
    intro h
    apply h1
    apply pos_injective base
    rw [h, pos_cSucc_self hL base]
  omega

/-- If `j₂` lies strictly between `cSucc base` and `j₁` in cyclic position,
then `j₂` lies on the open cycle arc from `cSucc base` to `j₁`. -/
lemma onOpen_cSucc_of_pos_lt {L : ℕ} {base j1 j2 : Fin L} (hL : 3 ≤ L)
    (h1 : 2 ≤ pos base j1) (h2 : 2 ≤ pos base j2)
    (hlt : pos base j2 < pos base j1) :
    OnOpen (cSucc base) j1 j2 := by
  unfold OnOpen
  have hcs : pos base (cSucc base) = 1 := pos_cSucc_self hL base
  have hfd2 : fdist (cSucc base) j2 = pos base j2 - 1 := by
    have hle : pos base (cSucc base) ≤ pos base j2 := by omega
    rw [fdist_eq_sub_of_pos_le base (cSucc base) j2 hle, hcs]
  have hfd1 : fdist (cSucc base) j1 = pos base j1 - 1 := by
    have hle : pos base (cSucc base) ≤ pos base j1 := by omega
    rw [fdist_eq_sub_of_pos_le base (cSucc base) j1 hle, hcs]
  rw [hfd2, hfd1]
  omega

/-- If `j₂` lies strictly after `j₁` relative to `base`, then `j₂` lies on
the open cycle arc from `j₁` to `base`. -/
lemma onOpen_base_of_pos_lt {L : ℕ} {base j1 j2 : Fin L}
    (h1 : 0 < pos base j1) (h2 : pos base j1 < pos base j2) (hj : j1 ≠ j2) :
    OnOpen j1 base j2 := by
  unfold OnOpen
  have hfd12 : fdist j1 j2 = pos base j2 - pos base j1 :=
    fdist_eq_sub_of_pos_le base j1 j2 (le_of_lt h2)
  have hfd1b : fdist j1 base = L - pos base j1 := by
    have h := fdist_eq_wrap_of_pos_gt base j1 base (by rw [pos_self]; exact h1)
    rw [pos_self, Nat.add_zero] at h
    exact h
  have hpos : 0 < fdist j1 j2 := fdist_pos_of_ne hj
  rw [hfd1b, hfd12]
  have hpos' : 0 < pos base j2 - pos base j1 := by
    rwa [hfd12] at hpos
  have hltL : pos base j2 < L := pos_lt base j2
  omega

/-- An endpoint in `U`: the successor of an attachment vertex. -/
def UEnd (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V)
    (j : Fin L) : Prop :=
  ∃ a, AttIdx G cyc H a ∧ j = cSucc a

/-- An endpoint in `W`: the predecessor of an attachment vertex. -/
def WEnd (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V)
    (j : Fin L) : Prop :=
  ∃ a, AttIdx G cyc H a ∧ j = cPred a

/-- **Lemma 2(1), U-U case.** If both arc endpoints lie in `U`, then `y₂`
lies on the open cycle arc from `x₂` to `y₁`. -/
lemma lemma2_UU {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    {i1 i2 j1 j2 : Fin L} (hi2 : i2 = cSucc i1)
    (hU1 : UEnd G cyc H j1) (hU2 : UEnd G cyc H j2)
    (h_i1j1 : j1 ≠ i1) (h_j1i2 : j1 ≠ i2)
    (h_i1j2 : j2 ≠ i1) (h_j2i2 : j2 ≠ i2) (h_j12 : j1 ≠ j2)
    (B1 : Arc G cyc H (cyc i1) (cyc j1))
    (B2 : Arc G cyc H (cyc i2) (cyc j2)) :
    OnOpen i2 j1 j2 := by
  obtain ⟨a1, ha1, hj1⟩ := hU1
  obtain ⟨a2, ha2, hj2⟩ := hU2
  by_cases hcross : fdist i1 j1 < fdist i1 j2
  · exact (false_cross_UU hmax hconn hdisj hi2 ha1 ha2 hj1 hj2
      h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 hcross B1 B2).elim
  · have hL : 3 ≤ L := hmax.1.1
    have hp1 : 2 ≤ pos i1 j1 := pos_ge_two_of_ne hL h_i1j1 (by simpa [hi2] using h_j1i2)
    have hp2 : 2 ≤ pos i1 j2 := pos_ge_two_of_ne hL h_i1j2 (by simpa [hi2] using h_j2i2)
    have hne : pos i1 j1 ≠ pos i1 j2 := fun h => h_j12 (pos_injective i1 h)
    have hn : ¬ pos i1 j1 < pos i1 j2 := by simpa [pos] using hcross
    have hlt : pos i1 j2 < pos i1 j1 := by omega
    rw [hi2]
    exact onOpen_cSucc_of_pos_lt hL hp1 hp2 hlt

/-- **Lemma 2(1), W-W case.** If both arc endpoints lie in `W`, then `y₂`
lies on the open cycle arc from `x₂` to `y₁`. -/
lemma lemma2_WW {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    {i1 i2 j1 j2 : Fin L} (hi2 : i2 = cSucc i1)
    (hW1 : WEnd G cyc H j1) (hW2 : WEnd G cyc H j2)
    (h_i1j1 : j1 ≠ i1) (h_j1i2 : j1 ≠ i2)
    (h_i1j2 : j2 ≠ i1) (h_j2i2 : j2 ≠ i2) (h_j12 : j1 ≠ j2)
    (B1 : Arc G cyc H (cyc i1) (cyc j1))
    (B2 : Arc G cyc H (cyc i2) (cyc j2)) :
    OnOpen i2 j1 j2 := by
  obtain ⟨a1, ha1, hj1⟩ := hW1
  obtain ⟨a2, ha2, hj2⟩ := hW2
  by_cases hcross : fdist i1 j1 < fdist i1 j2
  · exact (false_cross_WW hmax hconn hdisj hi2 ha1 ha2 hj1 hj2
      h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 hcross B1 B2).elim
  · have hL : 3 ≤ L := hmax.1.1
    have hp1 : 2 ≤ pos i1 j1 := pos_ge_two_of_ne hL h_i1j1 (by simpa [hi2] using h_j1i2)
    have hp2 : 2 ≤ pos i1 j2 := pos_ge_two_of_ne hL h_i1j2 (by simpa [hi2] using h_j2i2)
    have hne : pos i1 j1 ≠ pos i1 j2 := fun h => h_j12 (pos_injective i1 h)
    have hn : ¬ pos i1 j1 < pos i1 j2 := by simpa [pos] using hcross
    have hlt : pos i1 j2 < pos i1 j1 := by omega
    rw [hi2]
    exact onOpen_cSucc_of_pos_lt hL hp1 hp2 hlt

/-- **Lemma 2(2), U-W case.** If `y₁ ∈ U` and `y₂ ∈ W`, then `y₂` lies on
the open cycle arc from `x₂` to `y₁`. -/
lemma lemma2_UW {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    {i1 i2 j1 j2 : Fin L} (hi2 : i2 = cSucc i1)
    (hU1 : UEnd G cyc H j1) (hW2 : WEnd G cyc H j2)
    (h_i1j1 : j1 ≠ i1) (h_j1i2 : j1 ≠ i2)
    (h_i1j2 : j2 ≠ i1) (h_j2i2 : j2 ≠ i2) (h_j12 : j1 ≠ j2)
    (B1 : Arc G cyc H (cyc i1) (cyc j1))
    (B2 : Arc G cyc H (cyc i2) (cyc j2)) :
    OnOpen i2 j1 j2 := by
  obtain ⟨a1, ha1, hj1⟩ := hU1
  obtain ⟨a2, ha2, hj2⟩ := hW2
  by_cases hcross : fdist i1 j1 < fdist i1 j2
  · exact (false_cross_UW hmax hconn hdisj hi2 ha1 ha2 hj1 hj2
      h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 hcross B1 B2).elim
  · have hL : 3 ≤ L := hmax.1.1
    have hp1 : 2 ≤ pos i1 j1 := pos_ge_two_of_ne hL h_i1j1 (by simpa [hi2] using h_j1i2)
    have hp2 : 2 ≤ pos i1 j2 := pos_ge_two_of_ne hL h_i1j2 (by simpa [hi2] using h_j2i2)
    have hne : pos i1 j1 ≠ pos i1 j2 := fun h => h_j12 (pos_injective i1 h)
    have hn : ¬ pos i1 j1 < pos i1 j2 := by simpa [pos] using hcross
    have hlt : pos i1 j2 < pos i1 j1 := by omega
    rw [hi2]
    exact onOpen_cSucc_of_pos_lt hL hp1 hp2 hlt

/-- **Lemma 2(3), W-U case.** If `y₁ ∈ W` and `y₂ ∈ U`, then `y₂` lies on
the open cycle arc from `y₁` to `x₁`. -/
lemma lemma2_WU {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ w ∈ H, ∀ i : Fin L, w ≠ cyc i)
    {i1 i2 j1 j2 : Fin L} (hi2 : i2 = cSucc i1)
    (hW1 : WEnd G cyc H j1) (hU2 : UEnd G cyc H j2)
    (h_i1j1 : j1 ≠ i1) (h_j1i2 : j1 ≠ i2)
    (h_i1j2 : j2 ≠ i1) (h_j2i2 : j2 ≠ i2) (h_j12 : j1 ≠ j2)
    (B1 : Arc G cyc H (cyc i1) (cyc j1))
    (B2 : Arc G cyc H (cyc i2) (cyc j2)) :
    OnOpen j1 i1 j2 := by
  obtain ⟨a1, ha1, hj1⟩ := hW1
  obtain ⟨a2, ha2, hj2⟩ := hU2
  by_cases hcross : fdist i1 j2 < fdist i1 j1
  · exact (false_cross_WU hmax hconn hdisj hi2 ha1 ha2 hj1 hj2
      h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 hcross B1 B2).elim
  · have hL : 3 ≤ L := hmax.1.1
    have hp1 : 2 ≤ pos i1 j1 := pos_ge_two_of_ne hL h_i1j1 (by simpa [hi2] using h_j1i2)
    have hp2 : 2 ≤ pos i1 j2 := pos_ge_two_of_ne hL h_i1j2 (by simpa [hi2] using h_j2i2)
    have hn : ¬ pos i1 j2 < pos i1 j1 := by simpa [pos] using hcross
    have hne : pos i1 j1 ≠ pos i1 j2 := fun h => h_j12 (pos_injective i1 h)
    have hlt : pos i1 j1 < pos i1 j2 := by omega
    exact onOpen_base_of_pos_lt (base := i1) (j1 := j1) (j2 := j2)
      (by omega) hlt h_j12

end ProofGen.Conjecture199.BJArcLemma2
