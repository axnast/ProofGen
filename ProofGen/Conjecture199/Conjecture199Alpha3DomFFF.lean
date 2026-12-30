import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# WOWII Conjecture 199 — `(F, F, F)` Pattern Core (`W20-Lean-FFF`)

Ported into `ProofGen` from `scratch/c199_w20_fff_lean/FFF.lean` (compiled &
axiom-audited by `W20-Lean-FFF`, zero `sorry`, zero custom axioms).

Contains:
- `IsInducedP5`, `IsInducedT5`, `P5Free`, `T5Free`, `DominatingC5`, `Tmask`
- `FFFContext`, `FFFTriple`, `mask`
- `p5_of_mask_singleton`, `p5_of_mask_adjacent_pair`, `t5_of_mask_distance2_pair`
- `card2_shape`, **`mask_card_ge_three` (Lemma L1)**
- **`cross_hole_adj` (Step 2.3 cross-hole `P_5`)**

Reference: `c199_w19_fff_report.md` (`W19-Alpha3Dom-FFF`),
`c199_w20_fff_lean_report.md` (`W20-Lean-FFF`).
-/

open SimpleGraph Finset

namespace ProofGen.Conjecture199.Alpha3DomFFF

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## Forbidden induced subgraphs -/

/-- `a - b - c - d - e` is an induced `P_5` in this order. -/
def IsInducedP5 (G : SimpleGraph V) (a b c d e : V) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧
  ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj a e ∧
  ¬ G.Adj b d ∧ ¬ G.Adj b e ∧ ¬ G.Adj c e

/-- The fork `T_5`: center `c0`, leaves `l1, l2, l3`, pendant `d` attached to `l3`. -/
def IsInducedT5 (G : SimpleGraph V) (c0 l1 l2 l3 d : V) : Prop :=
  G.Adj c0 l1 ∧ G.Adj c0 l2 ∧ G.Adj c0 l3 ∧ G.Adj l3 d ∧
  ¬ G.Adj l1 l2 ∧ ¬ G.Adj l1 l3 ∧ ¬ G.Adj l2 l3 ∧
  ¬ G.Adj l1 d ∧ ¬ G.Adj l2 d ∧ ¬ G.Adj c0 d

def P5Free (G : SimpleGraph V) : Prop := ∀ a b c d e : V, ¬ IsInducedP5 G a b c d e
def T5Free (G : SimpleGraph V) : Prop := ∀ c0 l1 l2 l3 d : V, ¬ IsInducedT5 G c0 l1 l2 l3 d

/-! ## C5 data -/

/-- Consecutive in the 5-cycle (undirected). -/
def C5Adj (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

instance : DecidableRel C5Adj := fun i j => by unfold C5Adj; infer_instance

/-- A dominating induced `C_5` with an explicit indexing. -/
structure DominatingC5 (G : SimpleGraph V) (cyc : Fin 5 → V) : Prop where
  inj : Function.Injective cyc
  adj_iff : ∀ i j : Fin 5, G.Adj (cyc i) (cyc j) ↔ C5Adj i j
  dominating : ∀ v : V, v ∉ Set.range cyc → ∃ i : Fin 5, G.Adj v (cyc i)

/-- The `T_t` mask: `{t, t+1, t+2}` as a `Finset`. -/
def Tmask (t : Fin 5) : Finset (Fin 5) := {t, t + 1, t + 2}

lemma Tmask_compl (t : Fin 5) : (Finset.univ : Finset (Fin 5)) \ Tmask t = {t + 3, t + 4} := by
  fin_cases t <;> decide

lemma card_Tmask (t : Fin 5) : (Tmask t).card = 3 := by
  fin_cases t <;> decide

lemma mem_Tmask_self (t : Fin 5) : t ∈ Tmask t := by simp [Tmask]
lemma mem_Tmask_add1 (t : Fin 5) : t + 1 ∈ Tmask t := by simp [Tmask]
lemma mem_Tmask_add2 (t : Fin 5) : t + 2 ∈ Tmask t := by simp [Tmask]
lemma not_mem_Tmask_add3 (t : Fin 5) : t + 3 ∉ Tmask t := by fin_cases t <;> decide
lemma not_mem_Tmask_add4 (t : Fin 5) : t + 4 ∉ Tmask t := by fin_cases t <;> decide

lemma Tmask_injective : Function.Injective Tmask := by
  intro s t h
  revert h
  fin_cases s <;> fin_cases t <;> decide

lemma c5Adj_add1 (i : Fin 5) : C5Adj i (i + 1) := Or.inl rfl
lemma c5Adj_succ (i : Fin 5) : C5Adj (i + 4) i := by
  left
  fin_cases i <;> decide

lemma not_c5Adj_add2 (i : Fin 5) : ¬ C5Adj i (i + 2) := by
  fin_cases i <;> decide
lemma not_c5Adj_add3 (i : Fin 5) : ¬ C5Adj i (i + 3) := by
  fin_cases i <;> decide

/-! ## Hypothesis bundle -/

structure FFFContext (G : SimpleGraph V) (cyc : Fin 5 → V) : Prop where
  p5free : P5Free G
  t5free : T5Free G
  alpha_le3 : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ 3
  C5 : DominatingC5 G cyc
  noDomClique : ∀ K : Finset V, G.IsClique (K : Set V) → ∃ x : V, x ∉ K ∧ ∀ y ∈ K, ¬ G.Adj x y

/-- The full-mask triple hypothesis. -/
structure FFFTriple (G : SimpleGraph V) (cyc : Fin 5 → V) (p q r : V) : Prop where
  indep : G.IsIndepSet ({p, q, r} : Set V)
  card3 : ({p, q, r} : Finset V).card = 3
  p_full : ∀ i : Fin 5, G.Adj p (cyc i)
  q_full : ∀ i : Fin 5, G.Adj q (cyc i)
  r_full : ∀ i : Fin 5, G.Adj r (cyc i)
  p_off : ∀ i : Fin 5, p ≠ cyc i
  q_off : ∀ i : Fin 5, q ≠ cyc i
  r_off : ∀ i : Fin 5, r ≠ cyc i

/-! ## Small helpers -/

lemma adj_cyc {cyc : Fin 5 → V} (hC5 : DominatingC5 G cyc) {i j : Fin 5} :
    G.Adj (cyc i) (cyc j) ↔ C5Adj i j := hC5.adj_iff i j

lemma not_adj_cyc {cyc : Fin 5 → V} (hC5 : DominatingC5 G cyc) {i j : Fin 5} (h : ¬ C5Adj i j) :
    ¬ G.Adj (cyc i) (cyc j) := by rwa [adj_cyc hC5]

lemma mem_range_cyc_iff {cyc : Fin 5 → V} {v : V} : v ∈ Set.range cyc ↔ ∃ i, cyc i = v := Iff.rfl

/-- Membership in the C-mask of a vertex `w`. -/
def inMask (G : SimpleGraph V) [DecidableRel G.Adj] (cyc : Fin 5 → V) (w : V) (i : Fin 5) : Prop :=
  G.Adj w (cyc i)

instance (cyc : Fin 5 → V) (w : V) : DecidablePred (inMask G cyc w) := fun i => by
  unfold inMask; infer_instance

def mask (G : SimpleGraph V) [DecidableRel G.Adj] (cyc : Fin 5 → V) (w : V) : Finset (Fin 5) :=
  Finset.univ.filter (fun i => G.Adj w (cyc i))

@[simp] lemma mem_mask {cyc : Fin 5 → V} {w : V} {i : Fin 5} :
    i ∈ mask G cyc w ↔ G.Adj w (cyc i) := by
  simp [mask]

lemma mask_nonempty_of_dominating {cyc : Fin 5 → V} (hC5 : DominatingC5 G cyc)
    {w : V} (hw : w ∉ Set.range cyc) : (mask G cyc w).Nonempty := by
  rcases hC5.dominating w hw with ⟨i, hi⟩
  exact ⟨i, by simp [hi]⟩

/-! ## Lemma L1: every off-cycle vertex has mask size >= 3 -/

/-- L1, case `|M(w)| = 1`: mask `{i}` gives induced `P_5` `w - c_i - c_{i+1} - c_{i+2} - c_{i+3}`. -/
lemma p5_of_mask_singleton {cyc : Fin 5 → V} (hC5 : DominatingC5 G cyc)
    {w : V} (_hw : w ∉ Set.range cyc) {i : Fin 5} (hmask : mask G cyc w = {i}) :
    IsInducedP5 G w (cyc i) (cyc (i + 1)) (cyc (i + 2)) (cyc (i + 3)) := by
  have hwi : G.Adj w (cyc i) := mem_mask.mp (by simp [hmask])
  have hwi1 : ¬ G.Adj w (cyc (i + 1)) := fun h => by
    have := mem_mask.mpr h; revert this; fin_cases i <;> simp [hmask]
  have hwi2 : ¬ G.Adj w (cyc (i + 2)) := fun h => by
    have := mem_mask.mpr h; revert this; fin_cases i <;> simp [hmask]
  have hwi3 : ¬ G.Adj w (cyc (i + 3)) := fun h => by
    have := mem_mask.mpr h; revert this; fin_cases i <;> simp [hmask]
  refine ⟨hwi, ?_, ?_, ?_, hwi1, hwi2, hwi3, ?_, ?_, ?_⟩
  · exact (adj_cyc hC5).2 (by fin_cases i <;> decide)
  · exact (adj_cyc hC5).2 (by fin_cases i <;> decide)
  · exact (adj_cyc hC5).2 (by fin_cases i <;> decide)
  · exact not_adj_cyc hC5 (by fin_cases i <;> decide)
  · exact not_adj_cyc hC5 (by fin_cases i <;> decide)
  · exact not_adj_cyc hC5 (by fin_cases i <;> decide)

/-- L1, case `|M(w)| = 2` adjacent: mask `{i, i+1}` gives induced `P_5`
`w - c_{i+1} - c_{i+2} - c_{i+3} - c_{i+4}`. -/
lemma p5_of_mask_adjacent_pair {cyc : Fin 5 → V} (hC5 : DominatingC5 G cyc)
    {w : V} (_hw : w ∉ Set.range cyc) {i : Fin 5} (hmask : mask G cyc w = {i, i + 1}) :
    IsInducedP5 G w (cyc (i + 1)) (cyc (i + 2)) (cyc (i + 3)) (cyc (i + 4)) := by
  have hwi1 : G.Adj w (cyc (i + 1)) := mem_mask.mp (by simp [hmask])
  have hwi2 : ¬ G.Adj w (cyc (i + 2)) := fun h => by
    have := mem_mask.mpr h; revert this; fin_cases i <;> simp [hmask]
  have hwi3 : ¬ G.Adj w (cyc (i + 3)) := fun h => by
    have := mem_mask.mpr h; revert this; fin_cases i <;> simp [hmask]
  have hwi4 : ¬ G.Adj w (cyc (i + 4)) := fun h => by
    have := mem_mask.mpr h; revert this; fin_cases i <;> simp [hmask]
  refine ⟨hwi1, ?_, ?_, ?_, hwi2, hwi3, hwi4, ?_, ?_, ?_⟩
  · exact (adj_cyc hC5).2 (by fin_cases i <;> decide)
  · exact (adj_cyc hC5).2 (by fin_cases i <;> decide)
  · exact (adj_cyc hC5).2 (by fin_cases i <;> decide)
  · exact not_adj_cyc hC5 (by fin_cases i <;> decide)
  · exact not_adj_cyc hC5 (by fin_cases i <;> decide)
  · exact not_adj_cyc hC5 (by fin_cases i <;> decide)

/-- L1, case `|M(w)| = 2` distance-2: mask `{i, i+2}` gives induced `T_5`
`{c_i; w, c_{i+1}, c_{i+4}}` with pendant `c_{i+3}` at `c_{i+4}`. -/
lemma t5_of_mask_distance2_pair {cyc : Fin 5 → V} (hC5 : DominatingC5 G cyc)
    {w : V} (_hw : w ∉ Set.range cyc) {i : Fin 5} (hmask : mask G cyc w = {i, i + 2}) :
    IsInducedT5 G (cyc i) w (cyc (i + 1)) (cyc (i + 4)) (cyc (i + 3)) := by
  have hwi : G.Adj w (cyc i) := mem_mask.mp (by simp [hmask])
  have hwi1 : ¬ G.Adj w (cyc (i + 1)) := fun h => by
    have := mem_mask.mpr h; revert this; fin_cases i <;> simp [hmask]
  have hwi3 : ¬ G.Adj w (cyc (i + 3)) := fun h => by
    have := mem_mask.mpr h; revert this; fin_cases i <;> simp [hmask]
  have hwi4 : ¬ G.Adj w (cyc (i + 4)) := fun h => by
    have := mem_mask.mpr h; revert this; fin_cases i <;> simp [hmask]
  refine ⟨?_, ?_, ?_, ?_, hwi1, hwi4, ?_, hwi3, ?_, ?_⟩
  · exact hwi.symm
  · exact (adj_cyc hC5).2 (by fin_cases i <;> decide)
  · exact (adj_cyc hC5).2 (by fin_cases i <;> decide)
  · exact (adj_cyc hC5).2 (by fin_cases i <;> decide)
  · exact not_adj_cyc hC5 (by fin_cases i <;> decide)
  · exact not_adj_cyc hC5 (by fin_cases i <;> decide)
  · exact not_adj_cyc hC5 (by fin_cases i <;> decide)

/-- A card-2 Finset of `Fin 5` is either an adjacent pair or a distance-2 pair. -/
lemma card2_shape {s : Finset (Fin 5)} (hs : s.card = 2) :
    (∃ i : Fin 5, s = {i, i + 1}) ∨ (∃ i : Fin 5, s = {i, i + 2}) := by
  rw [Finset.card_eq_two] at hs
  rcases hs with ⟨a, b, hab, rfl⟩
  fin_cases a <;> fin_cases b <;> first
    | exact (hab (by decide)).elim
    | exact Or.inl ⟨0, by decide⟩
    | exact Or.inl ⟨1, by decide⟩
    | exact Or.inl ⟨2, by decide⟩
    | exact Or.inl ⟨3, by decide⟩
    | exact Or.inl ⟨4, by decide⟩
    | exact Or.inr ⟨0, by decide⟩
    | exact Or.inr ⟨1, by decide⟩
    | exact Or.inr ⟨2, by decide⟩
    | exact Or.inr ⟨3, by decide⟩
    | exact Or.inr ⟨4, by decide⟩

/-- Lemma L1: every off-cycle vertex has mask size >= 3. -/
lemma mask_card_ge_three {cyc : Fin 5 → V} (hC5 : DominatingC5 G cyc)
    (hP5 : P5Free G) (hT5 : T5Free G) {w : V} (hw : w ∉ Set.range cyc) :
    3 ≤ (mask G cyc w).card := by
  by_contra hlt
  push Not at hlt
  have hle2 : (mask G cyc w).card ≤ 2 := by omega
  have hne0 : (mask G cyc w).card ≠ 0 := by
    intro h0
    have hempty : mask G cyc w = ∅ := card_eq_zero.mp h0
    rcases hC5.dominating w hw with ⟨i, hi⟩
    have : i ∈ mask G cyc w := mem_mask.mpr hi
    simp [hempty] at this
  have hcard : (mask G cyc w).card = 0 ∨ (mask G cyc w).card = 1 ∨ (mask G cyc w).card = 2 := by
    omega
  rcases hcard with hk | hk | hk
  · exact (hne0 hk).elim
  · rw [Finset.card_eq_one] at hk
    rcases hk with ⟨i, hi⟩
    exact hP5 w (cyc i) (cyc (i + 1)) (cyc (i + 2)) (cyc (i + 3))
      (p5_of_mask_singleton hC5 hw hi)
  · rcases card2_shape hk with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact hP5 w (cyc (i + 1)) (cyc (i + 2)) (cyc (i + 3)) (cyc (i + 4))
        (p5_of_mask_adjacent_pair hC5 hw hi)
    · exact hT5 (cyc i) w (cyc (i + 1)) (cyc (i + 4)) (cyc (i + 3))
        (t5_of_mask_distance2_pair hC5 hw hi)

/-! ## Step 2.3 cross-hole adjacency -/

/-- Cross adjacency (Step 2.3): for full-mask `q`-hole `a` and full-mask `r`-hole `b`,
non-adjacency yields `P_5` `q - b - p - a - r`. -/
lemma cross_hole_adj {cyc : Fin 5 → V} (ctx : FFFContext G cyc)
    {p q r a b : V}
    (_indep : G.IsIndepSet ({p, q, r} : Set V))
    (_card3 : ({p, q, r} : Finset V).card = 3)
    (hpq : ¬ G.Adj p q) (hpr : ¬ G.Adj p r) (hqr : ¬ G.Adj q r)
    (ha_p : G.Adj a p) (ha_r : G.Adj a r) (ha_q : ¬ G.Adj a q)
    (hb_p : G.Adj b p) (hb_q : G.Adj b q) (hb_r : ¬ G.Adj b r)
    (hab : ¬ G.Adj a b) : False := by
  refine ctx.p5free q b p a r ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hb_q.symm
  · exact hb_p
  · exact ha_p.symm
  · exact ha_r
  · exact fun h => hpq h.symm
  · exact fun h => ha_q h.symm
  · exact hqr
  · exact fun h => hab h.symm
  · exact hb_r
  · exact hpr

end ProofGen.Conjecture199.Alpha3DomFFF
