module

public import ProofGen.Conjecture199.Conjecture199Toughness
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Conjecture 199: masks for domination by a clique or a `C5`

This file develops the mask toolkit for the two walls used to close the `α ≥ 4` bottleneck
of Conjecture 199:

1. `exists_dominating_clique_of_four_le_indepNum` (Alpha4): a connected `{P5, K14}`-free graph
   with `α ≥ 4` has a dominating clique;
2. `exists_dominating_clique_or_c5`: a connected `P5`-free graph has a dominating clique or a
   dominating induced `C5` (Bacsó-Tuza / Cozzens-Kelleher, `C5` form).

Contents:

* the vocabulary `P5Free`, `K14Free`, `IsDominating`, `IsInducedC5`, `maskOf`,
  `AdmissibleMask` (with `IsInducedPath5` / `IsInducedK14`), and the bridge from
  `largestInducedTreeSize G ≤ 4` to `P5Free G` and `K14Free G`;
* the cyclic index API on `Fin 5` (`csucc`, `cprev`) for `cycleGraph 5`;
* Lemma 1 of the mask analysis (`admissibleMask_maskOf`): the mask of a vertex outside a
  `C5` in a `P5`-free graph is admissible;
* the mask templates feeding Lemma B (a `{P5, K14}`-free graph with a dominating induced `C5`
  has `α ≤ 3`): an induced `K14` from two masks (`false_of_two_masks_avoid_pair`), from four
  masks (`false_of_four_masks_contain`) and with three masks around a cycle vertex
  (`false_of_three_masks_around`); an induced `P5` from two separated masks
  (`false_of_masks_separated`), from three consecutive cycle vertices plus two masks
  (`false_of_masks_consecutive_three`), from four consecutive cycle vertices plus one mask
  (`false_of_masks_four_consecutive`) and from the `{i, i+1, i+3}` template
  (`false_of_masks_opposite`);
* the mask-level predicates `MaskK2`, `MaskK3`, `MaskK3b`, `MaskT5`, `MaskT4`, `MaskTn1`
  (and their conjunction `MaskAll`) that a `{P5, K14}`-free configuration must satisfy;
* `exists_adj_pair_of_three` and `card_inter_le_two`: an independent set meets a `C5` in at
  most two vertices.

No proof uses `native_decide` or any axiom beyond the standard three.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false

@[expose] public section

open SimpleGraph ProofGen.Conjecture84

namespace ProofGen.Conjecture199

open ProofGen.Conjecture199.Toughness

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## 1. Vocabulary -/

/-- The cyclic successor `i ↦ i + 1` on `Fin 5`. -/
def csucc (i : Fin 5) : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩

/-- The cyclic predecessor `i ↦ i - 1` on `Fin 5`. -/
def cprev (i : Fin 5) : Fin 5 := ⟨(i.val + 4) % 5, Nat.mod_lt _ (by norm_num)⟩

/-- `a b c d e` induces a path `P5` in `G` (in this order). -/
def IsInducedPath5 (G : SimpleGraph α) (a b c d e : α) : Prop :=
  Function.Injective ![a, b, c, d, e] ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj a e ∧
    ¬ G.Adj b d ∧ ¬ G.Adj b e ∧ ¬ G.Adj c e

/-- `G` has no induced `P5`. -/
def P5Free (G : SimpleGraph α) : Prop :=
  ∀ a b c d e : α, ¬ IsInducedPath5 G a b c d e

/-- `x a b c d` induces a claw `K_{1,4}` in `G` (centre `x`). -/
def IsInducedK14 (G : SimpleGraph α) (x a b c d : α) : Prop :=
  Function.Injective ![x, a, b, c, d] ∧
    G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ G.Adj x d ∧
    ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧
    ¬ G.Adj b c ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d

/-- `G` has no induced `K_{1,4}`. -/
def K14Free (G : SimpleGraph α) : Prop :=
  ∀ x a b c d : α, ¬ IsInducedK14 G x a b c d

/-- `D` is a dominating set: every vertex lies in `D` or has a neighbour in `D`. -/
def IsDominating (G : SimpleGraph α) (D : Finset α) : Prop :=
  ∀ v : α, v ∈ D ∨ ∃ d ∈ D, G.Adj v d

/-- The map `c : Fin 5 → α` induces a `C5` in `G`: it is injective and the only edges
between its vertices are the cyclic ones. -/
def IsInducedC5 (G : SimpleGraph α) (c : Fin 5 → α) : Prop :=
  Function.Injective c ∧ ∀ i j : Fin 5, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j

/-- The mask of `x` on the cycle `c`: the indices `i` with `x` adjacent to `c i`. -/
noncomputable def maskOf (G : SimpleGraph α) (c : Fin 5 → α) (x : α) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter (fun i => G.Adj x (c i))

/-- An admissible mask: at least two indices, and not exactly a pair of adjacent
`C`-vertices.  These are exactly the masks of a vertex of a `P5`-free graph with a
`C5` (report Lemma 1): a singleton or an adjacent pair would give an induced `P5`. -/
def AdmissibleMask (M : Finset (Fin 5)) : Prop :=
  2 ≤ M.card ∧ ¬ ∃ i j : Fin 5, (cycleGraph 5).Adj i j ∧ M = {i, j}

/-! ## 2. The cyclic index API on `Fin 5` -/

lemma csucc_val (i : Fin 5) : (csucc i).val = (i.val + 1) % 5 := rfl

lemma cprev_val (i : Fin 5) : (cprev i).val = (i.val + 4) % 5 := rfl

lemma cprev_csucc (i : Fin 5) : cprev (csucc i) = i := by fin_cases i <;> rfl

lemma csucc_cprev (i : Fin 5) : csucc (cprev i) = i := by fin_cases i <;> rfl

lemma csucc_injective : Function.Injective csucc := by
  intro i j h
  have := congrArg cprev h
  rwa [cprev_csucc, cprev_csucc] at this

lemma csucc_ne_self (i : Fin 5) : csucc i ≠ i := by fin_cases i <;> decide

lemma csucc_sq_ne_self (i : Fin 5) : csucc (csucc i) ≠ i := by fin_cases i <;> decide

lemma csucc_sq_ne_succ (i : Fin 5) : csucc (csucc i) ≠ csucc i :=
  fun h => csucc_ne_self i (csucc_injective h)

lemma csucc_three_ne_self (i : Fin 5) : csucc (csucc (csucc i)) ≠ i := by fin_cases i <;> decide

lemma csucc_three_ne_succ (i : Fin 5) : csucc (csucc (csucc i)) ≠ csucc i := by
  fin_cases i <;> decide

lemma csucc_three_ne_sq (i : Fin 5) : csucc (csucc (csucc i)) ≠ csucc (csucc i) :=
  fun h => csucc_ne_self (csucc i) (csucc_injective (a₁ := csucc (csucc i)) (a₂ := csucc i) h)

/-- Adjacency in `cycleGraph 5`: the neighbours of `i` are `csucc i` and `cprev i`. -/
lemma cycleGraph_five_adj_iff (i j : Fin 5) :
    (cycleGraph 5).Adj i j ↔ j = csucc i ∨ j = cprev i := by
  fin_cases i <;> fin_cases j <;> simp [csucc, cprev, cycleGraph] <;> decide

lemma cycleGraph_five_adj_csucc (i : Fin 5) : (cycleGraph 5).Adj i (csucc i) :=
  (cycleGraph_five_adj_iff i _).mpr (Or.inl rfl)

lemma cycleGraph_five_adj_cprev (i : Fin 5) : (cycleGraph 5).Adj i (cprev i) :=
  (cycleGraph_five_adj_iff i _).mpr (Or.inr rfl)

lemma cycleGraph_five_not_adj_of_ne {i j : Fin 5} (h1 : j ≠ csucc i) (h2 : j ≠ cprev i) :
    ¬ (cycleGraph 5).Adj i j := by
  rw [cycleGraph_five_adj_iff]
  push Not
  exact ⟨h1, h2⟩

/-- The three-step `csucc` orbit: `csucc (csucc (csucc i)) = cprev (cprev i)`. -/
lemma csucc_three_eq_cprev_cprev (i : Fin 5) :
    csucc (csucc (csucc i)) = cprev (cprev i) := by fin_cases i <;> rfl

/-! ## 3. The forbidden induced subgraphs and the tree bridge -/

/-- `largestInducedTreeSize G ≤ 4` excludes induced `P5`s, in the `P5Free` form. -/
lemma p5Free_of_tree_le_four (G : SimpleGraph α) (ht : largestInducedTreeSize G ≤ 4) :
    P5Free G := by
  rintro a b c d e ⟨h5, hab, hbc, hcd, hde, hnac, hnad, hnae, hnbd, hnbe, hnce⟩
  exact no_induced_p5_of_tree_le_four G ht h5 hab hbc hcd hde hnac hnad hnae hnbd hnbe hnce

/-- `largestInducedTreeSize G ≤ 4` excludes induced claws `K_{1,4}`, in the `K14Free` form. -/
lemma k14Free_of_tree_le_four (G : SimpleGraph α) (ht : largestInducedTreeSize G ≤ 4) :
    K14Free G := by
  rintro x a b c d ⟨h5, hxa, hxb, hxc, hxd, hnab, hnac, hnad, hnbc, hnbd, hncd⟩
  exact no_induced_k14_of_tree_le_four G ht h5 hxa hxb hxc hxd hnab hnac hnad hnbc hnbd hncd

/-! ## 4. Masks -/

lemma mem_maskOf {G : SimpleGraph α} {c : Fin 5 → α} {x : α} {i : Fin 5} :
    i ∈ maskOf G c x ↔ G.Adj x (c i) := by
  classical
  simp [maskOf]

lemma not_mem_maskOf {G : SimpleGraph α} {c : Fin 5 → α} {x : α} {i : Fin 5} :
    i ∉ maskOf G c x ↔ ¬ G.Adj x (c i) := by
  rw [mem_maskOf]

lemma mem_image_univ_iff {c : Fin 5 → α} {x : α} :
    x ∈ Finset.univ.image c ↔ ∃ j, c j = x := by simp

/-- Adjacency between cycle vertices, from the cycle embedding hypothesis. -/
lemma adj_c_c_of_adj {G : SimpleGraph α} {c : Fin 5 → α}
    (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j) {i j : Fin 5}
    (h : (cycleGraph 5).Adj i j) : G.Adj (c i) (c j) :=
  (hcyc i j).mpr h

/-- Non-adjacency between cycle vertices, from the cycle embedding hypothesis. -/
lemma not_adj_c_c_of_not_adj {G : SimpleGraph α} {c : Fin 5 → α}
    (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j) {i j : Fin 5}
    (h : ¬ (cycleGraph 5).Adj i j) : ¬ G.Adj (c i) (c j) :=
  fun h' => h ((hcyc i j).mp h')

/-- The five-tuple `x, c i, c i1, c i2, c i3` is injective when the `c`-indices are
pairwise distinct and `x` is outside the cycle. -/
lemma injective_cons_c {c : Fin 5 → α} (hc : Function.Injective c)
    {x : α} (hx : ∀ j, x ≠ c j) {i i1 i2 i3 : Fin 5}
    (h1 : i1 ≠ i) (h2 : i2 ≠ i) (h3 : i3 ≠ i)
    (h12 : i2 ≠ i1) (h13 : i3 ≠ i1) (h23 : i3 ≠ i2) :
    Function.Injective ![x, c i, c i1, c i2, c i3] := by
  intro a b hab
  have hx' : ∀ j, c j ≠ x := fun j => (hx j).symm
  fin_cases a <;> fin_cases b <;> simp_all [hc.eq_iff]

/-- The five-tuple `x, c i, c i1, c i2, z` is injective when the `c`-indices are
pairwise distinct, and `x`, `z` are outside the cycle and distinct. -/
lemma injective_cons_c_tail {c : Fin 5 → α} (hc : Function.Injective c)
    {x z : α} (hx : ∀ j, x ≠ c j) (hz : ∀ j, z ≠ c j) (hxz : x ≠ z)
    {i i1 i2 : Fin 5} (h1 : i1 ≠ i) (h2 : i2 ≠ i) (h12 : i2 ≠ i1) :
    Function.Injective ![x, c i, c i1, c i2, z] := by
  intro a b hab
  have hx' : ∀ j, c j ≠ x := fun j => (hx j).symm
  have hz' : ∀ j, c j ≠ z := fun j => (hz j).symm
  fin_cases a <;> fin_cases b <;> simp_all [hc.eq_iff]

/-- The five-tuple `c i, c i1, c i2, c i3, x` is injective when the `c`-indices are
pairwise distinct and `x` is outside the cycle. -/
lemma injective_c_cons {c : Fin 5 → α} (hc : Function.Injective c)
    {x : α} (hx : ∀ j, x ≠ c j) {i i1 i2 i3 : Fin 5}
    (h1 : i1 ≠ i) (h2 : i2 ≠ i) (h3 : i3 ≠ i)
    (h12 : i2 ≠ i1) (h13 : i3 ≠ i1) (h23 : i3 ≠ i2) :
    Function.Injective ![c i, c i1, c i2, c i3, x] := by
  intro a b hab
  have hx' : ∀ j, c j ≠ x := fun j => (hx j).symm
  fin_cases a <;> fin_cases b <;> simp_all [hc.eq_iff]

/-! ## 5. Lemma 1: a single mask is admissible -/

/-- A singleton mask gives an induced `P5`. -/
lemma p5_of_mask_eq_singleton {G : SimpleGraph α} (hp5 : P5Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {x : α} (hx : x ∉ Finset.univ.image c) {i : Fin 5} (hM : maskOf G c x = {i}) : False := by
  have hxC : ∀ j, x ≠ c j := fun j h => hx (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hxadj : G.Adj x (c i) := mem_maskOf.mp (by rw [hM]; simp)
  have hxnot : ∀ j : Fin 5, j ≠ i → ¬ G.Adj x (c j) := by
    intro j hj hadj
    have hji : j = i := by
      have hmem : j ∈ maskOf G c x := mem_maskOf.mpr hadj
      rwa [hM, Finset.mem_singleton] at hmem
    exact hj hji
  refine hp5 x (c i) (c (csucc i)) (c (csucc (csucc i))) (c (csucc (csucc (csucc i))))
    ⟨injective_cons_c hc hxC (csucc_ne_self i) (csucc_sq_ne_self i) (csucc_three_ne_self i)
       (csucc_sq_ne_succ i) (csucc_three_ne_succ i) (csucc_three_ne_sq i),
     hxadj,
     adj_c_c_of_adj hcyc (cycleGraph_five_adj_csucc i),
     adj_c_c_of_adj hcyc (cycleGraph_five_adj_csucc (csucc i)),
     adj_c_c_of_adj hcyc (cycleGraph_five_adj_csucc (csucc (csucc i))),
     hxnot _ (csucc_ne_self i),
     hxnot _ (csucc_sq_ne_self i),
     hxnot _ (csucc_three_ne_self i),
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide),
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide),
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide)⟩

/-- An adjacent-pair mask gives an induced `P5`. -/
lemma p5_of_mask_eq_adj_pair {G : SimpleGraph α} (hp5 : P5Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {x : α} (hx : x ∉ Finset.univ.image c) {i j : Fin 5}
    (hij : (cycleGraph 5).Adj i j) (hM : maskOf G c x = {i, j}) : False := by
  have hxC : ∀ k, x ≠ c k := fun k h => hx (mem_image_univ_iff.mpr ⟨k, h.symm⟩)
  have hpair : ∃ i : Fin 5, maskOf G c x = {i, csucc i} := by
    rcases (cycleGraph_five_adj_iff i j).mp hij with h | h
    · exact ⟨i, by rw [hM, h]⟩
    · exact ⟨j, by rw [hM, h, csucc_cprev, Finset.pair_comm]⟩
  obtain ⟨i, hMi⟩ := hpair
  have hi : G.Adj x (c i) := mem_maskOf.mp (by rw [hMi]; simp)
  have hnot : ∀ k : Fin 5, k ≠ i → k ≠ csucc i → ¬ G.Adj x (c k) := by
    intro k h1 h2
    rw [← not_mem_maskOf, hMi]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1, h2⟩
  have h1 : cprev i ≠ i := by fin_cases i <;> decide
  have h2 : cprev (cprev i) ≠ i := by fin_cases i <;> decide
  have h3 : cprev (cprev (cprev i)) ≠ i := by fin_cases i <;> decide
  have h12 : cprev (cprev i) ≠ cprev i := by fin_cases i <;> decide
  have h13 : cprev (cprev (cprev i)) ≠ cprev i := by fin_cases i <;> decide
  have h23 : cprev (cprev (cprev i)) ≠ cprev (cprev i) := by fin_cases i <;> decide
  refine hp5 x (c i) (c (cprev i)) (c (cprev (cprev i))) (c (cprev (cprev (cprev i))))
    ⟨injective_cons_c hc hxC h1 h2 h3 h12 h13 h23,
     hi,
     adj_c_c_of_adj hcyc (cycleGraph_five_adj_cprev i),
     adj_c_c_of_adj hcyc (cycleGraph_five_adj_cprev (cprev i)),
     adj_c_c_of_adj hcyc (cycleGraph_five_adj_cprev (cprev (cprev i))),
     hnot _ h1 (by fin_cases i <;> decide),
     hnot _ h2 (by fin_cases i <;> decide),
     hnot _ h3 (by fin_cases i <;> decide),
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide),
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide),
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide)⟩

/-- **Lemma 1** (report §2.2): every mask of a vertex outside the cycle is admissible. -/
lemma admissibleMask_maskOf {G : SimpleGraph α} (hp5 : P5Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {x : α} (hx : x ∉ Finset.univ.image c) (hne : (maskOf G c x).Nonempty) :
    AdmissibleMask (maskOf G c x) := by
  constructor
  · have hpos : 0 < (maskOf G c x).card := Finset.card_pos.mpr hne
    by_contra h
    have h1 : (maskOf G c x).card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    exact p5_of_mask_eq_singleton hp5 hc hcyc hx hi
  · rintro ⟨i, j, hij, hM⟩
    exact p5_of_mask_eq_adj_pair hp5 hc hcyc hx hij hM
/-! ## 6. Mask templates: an induced `P5` or `K14` from a few masks -/

lemma cprev_ne_self (i : Fin 5) : cprev i ≠ i := by fin_cases i <;> decide

lemma csucc_ne_cprev (i : Fin 5) : csucc i ≠ cprev i := by fin_cases i <;> decide

lemma cprev_ne_csucc (i : Fin 5) : cprev i ≠ csucc i := by fin_cases i <;> decide

lemma csucc_sq_ne_cprev_sq (i : Fin 5) : csucc (csucc i) ≠ cprev (cprev i) := by
  fin_cases i <;> decide

lemma csucc_sq_ne_cprev (i : Fin 5) : csucc (csucc i) ≠ cprev i := by fin_cases i <;> decide

lemma csucc_three_ne_cprev (i : Fin 5) : csucc (csucc (csucc i)) ≠ cprev i := by
  fin_cases i <;> decide

/-- Note `csucc³ = cprev²` on `Fin 5` (both are `i - 2`): this equality, not a
disequality, is the true relation, recorded here for injectivity arguments. -/
lemma csucc_three_eq_cprev_sq (i : Fin 5) : csucc (csucc (csucc i)) = cprev (cprev i) := by
  fin_cases i <;> decide

lemma csucc_three_ne_cprev_three (i : Fin 5) :
    csucc (csucc (csucc i)) ≠ cprev (cprev (cprev i)) := by fin_cases i <;> decide

lemma injective_k14_c {c : Fin 5 → α} (hc : Function.Injective c) {x y : α}
    (hx : ∀ j, x ≠ c j) (hy : ∀ j, y ≠ c j) (hxy : x ≠ y) {i j k : Fin 5}
    (hij : j ≠ i) (hik : k ≠ i) (hjk : k ≠ j) :
    Function.Injective ![c i, c j, c k, x, y] := by
  have hx' : ∀ l, c l ≠ x := fun l => (hx l).symm
  have hy' : ∀ l, c l ≠ y := fun l => (hy l).symm
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [hc.eq_iff]

/-- Two outside vertices with a common `C`-neighbour `c i`, both non-adjacent to
`c (i-1)` and `c (i+1)`, give an induced `K_{1,4}` centred at `c i` (report Lemma 2). -/
lemma false_of_two_masks_avoid_pair {G : SimpleGraph α} (hk14 : K14Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {x y : α} (hx : x ∉ Finset.univ.image c) (hy : y ∉ Finset.univ.image c) (hxy : x ≠ y)
    (hxy' : ¬ G.Adj x y) {i : Fin 5} (hxi : i ∈ maskOf G c x) (hyi : i ∈ maskOf G c y)
    (hx1 : cprev i ∉ maskOf G c x) (hx2 : csucc i ∉ maskOf G c x)
    (hy1 : cprev i ∉ maskOf G c y) (hy2 : csucc i ∉ maskOf G c y) : False := by
  have hxC : ∀ j, x ≠ c j := fun j h => hx (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hyC : ∀ j, y ≠ c j := fun j h => hy (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  exact hk14 (c i) (c (cprev i)) (c (csucc i)) x y
    ⟨injective_k14_c hc hxC hyC hxy (cprev_ne_self i) (csucc_ne_self i) (csucc_ne_cprev i),
     adj_c_c_of_adj hcyc (cycleGraph_five_adj_cprev i),
     adj_c_c_of_adj hcyc (cycleGraph_five_adj_csucc i),
     (mem_maskOf.mp hxi).symm, (mem_maskOf.mp hyi).symm,
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide),
     fun h => (not_mem_maskOf.mp hx1) h.symm,
     fun h => (not_mem_maskOf.mp hy1) h.symm,
     fun h => (not_mem_maskOf.mp hx2) h.symm,
     fun h => (not_mem_maskOf.mp hy2) h.symm,
     hxy'⟩

/-- Four outside vertices, pairwise non-adjacent, all adjacent to `c i`, give an induced
`K_{1,4}` centred at `c i`. -/
lemma false_of_four_masks_contain {G : SimpleGraph α} (hk14 : K14Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) {v : Fin 4 → α} (hv : Function.Injective v)
    (hvc : ∀ k, v k ∉ Finset.univ.image c)
    (hind : ∀ k l, k ≠ l → ¬ G.Adj (v k) (v l)) {i : Fin 5}
    (h : ∀ k, G.Adj (v k) (c i)) : False := by
  have hvc' : ∀ k j, v k ≠ c j := fun k j hkj =>
    hvc k (mem_image_univ_iff.mpr ⟨j, hkj.symm⟩)
  refine hk14 (c i) (v 0) (v 1) (v 2) (v 3) ⟨?_, (h 0).symm, (h 1).symm, (h 2).symm, (h 3).symm,
    hind 0 1 (by decide), hind 0 2 (by decide), hind 0 3 (by decide),
    hind 1 2 (by decide), hind 1 3 (by decide), hind 2 3 (by decide)⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [hv.eq_iff]

/-- A `P5` from three outside vertices `x, y, z` and two non-adjacent cycle vertices
`c a`, `c b`: `x - c a - y - c b - z`. -/
lemma false_of_masks_separated {G : SimpleGraph α} (hp5 : P5Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {x y z : α} (hx : x ∉ Finset.univ.image c) (hy : y ∉ Finset.univ.image c)
    (hz : z ∉ Finset.univ.image c) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy' : ¬ G.Adj x y) (hxz' : ¬ G.Adj x z) (hyz' : ¬ G.Adj y z)
    {a b : Fin 5} (hab : a ≠ b) (hnab : ¬ (cycleGraph 5).Adj a b)
    (hxa : a ∈ maskOf G c x) (hya : a ∈ maskOf G c y) (hyb : b ∈ maskOf G c y)
    (hzb : b ∈ maskOf G c z) (hxb : b ∉ maskOf G c x) (hza : a ∉ maskOf G c z) : False := by
  have hxC : ∀ j, x ≠ c j := fun j h => hx (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hyC : ∀ j, y ≠ c j := fun j h => hy (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hzC : ∀ j, z ≠ c j := fun j h => hz (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hab' : c a ≠ c b := fun h => hab (hc h)
  refine hp5 x (c a) y (c b) z ⟨?_, mem_maskOf.mp hxa, (mem_maskOf.mp hya).symm,
    mem_maskOf.mp hyb, (mem_maskOf.mp hzb).symm,
    hxy', not_mem_maskOf.mp hxb, hxz',
    not_adj_c_c_of_not_adj hcyc hnab, fun h => (not_mem_maskOf.mp hza) h.symm, hyz'⟩
  have hx' : ∀ j, c j ≠ x := fun j => (hxC j).symm
  have hy' : ∀ j, c j ≠ y := fun j => (hyC j).symm
  have hz' : ∀ j, c j ≠ z := fun j => (hzC j).symm
  intro p q hpq
  fin_cases p <;> fin_cases q <;> simp_all [hc.eq_iff]

/-- A `P5` from two outside vertices `x`, `z` and three consecutive cycle vertices:
`x - c i - c (i+1) - c (i+2) - z`. -/
lemma false_of_masks_consecutive_three {G : SimpleGraph α} (hp5 : P5Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {x z : α} (hx : x ∉ Finset.univ.image c) (hz : z ∉ Finset.univ.image c) (hxz : x ≠ z)
    (hxz' : ¬ G.Adj x z) {i : Fin 5}
    (hxa : i ∈ maskOf G c x) (hxb : csucc i ∉ maskOf G c x)
    (hxc : csucc (csucc i) ∉ maskOf G c x)
    (hza : i ∉ maskOf G c z) (hzb : csucc i ∉ maskOf G c z)
    (hzc : csucc (csucc i) ∈ maskOf G c z) : False := by
  have hxC : ∀ j, x ≠ c j := fun j h => hx (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hzC : ∀ j, z ≠ c j := fun j h => hz (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  refine hp5 x (c i) (c (csucc i)) (c (csucc (csucc i))) z ⟨?_, mem_maskOf.mp hxa,
    adj_c_c_of_adj hcyc (cycleGraph_five_adj_csucc i),
    adj_c_c_of_adj hcyc (cycleGraph_five_adj_csucc (csucc i)),
    (mem_maskOf.mp hzc).symm,
    not_mem_maskOf.mp hxb,
    not_mem_maskOf.mp hxc, hxz',
    not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide),
    fun h => (not_mem_maskOf.mp hza) h.symm,
    fun h => (not_mem_maskOf.mp hzb) h.symm⟩
  exact injective_cons_c_tail hc hxC hzC hxz (csucc_ne_self i) (csucc_sq_ne_self i)
    (csucc_sq_ne_succ i)

/-- A `P5` from one outside vertex `x` and four consecutive cycle vertices:
`c i - c (i+1) - c (i+2) - c (i+3) - x`. -/
lemma false_of_masks_four_consecutive {G : SimpleGraph α} (hp5 : P5Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {x : α} (hx : x ∉ Finset.univ.image c) {i : Fin 5}
    (h0 : i ∉ maskOf G c x) (h1 : csucc i ∉ maskOf G c x)
    (h2 : csucc (csucc i) ∉ maskOf G c x) (h3 : csucc (csucc (csucc i)) ∈ maskOf G c x) : False := by
  have hxC : ∀ j, x ≠ c j := fun j h => hx (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  refine hp5 (c i) (c (csucc i)) (c (csucc (csucc i))) (c (csucc (csucc (csucc i)))) x
    ⟨?_, adj_c_c_of_adj hcyc (cycleGraph_five_adj_csucc i),
     adj_c_c_of_adj hcyc (cycleGraph_five_adj_csucc (csucc i)),
     adj_c_c_of_adj hcyc (cycleGraph_five_adj_csucc (csucc (csucc i))),
     (mem_maskOf.mp h3).symm,
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide),
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide),
     fun h => (not_mem_maskOf.mp h0) h.symm,
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide),
     fun h => (not_mem_maskOf.mp h1) h.symm,
     fun h => (not_mem_maskOf.mp h2) h.symm⟩
  exact injective_c_cons hc hxC (csucc_ne_self i) (csucc_sq_ne_self i) (csucc_three_ne_self i)
    (csucc_sq_ne_succ i) (csucc_three_ne_succ i) (csucc_three_ne_sq i)

/-- Three outside vertices, all adjacent to `c a` and all non-adjacent to `c (a-1)`, give
an induced `K_{1,4}` centred at `c a`. -/
lemma false_of_three_masks_around {G : SimpleGraph α} (hk14 : K14Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {v : Fin 3 → α} (hv : Function.Injective v)
    (hvc : ∀ k, v k ∉ Finset.univ.image c)
    (hind : ∀ k l, k ≠ l → ¬ G.Adj (v k) (v l)) {a : Fin 5}
    (h : ∀ k, G.Adj (v k) (c a)) (hprev : ∀ k, ¬ G.Adj (v k) (c (cprev a))) : False := by
  have hvc' : ∀ k j, v k ≠ c j := fun k j hkj =>
    hvc k (mem_image_univ_iff.mpr ⟨j, hkj.symm⟩)
  refine hk14 (c a) (c (cprev a)) (v 0) (v 1) (v 2)
    ⟨?_, adj_c_c_of_adj hcyc (cycleGraph_five_adj_cprev a), (h 0).symm, (h 1).symm, (h 2).symm,
     fun hh => hprev 0 hh.symm, fun hh => hprev 1 hh.symm, fun hh => hprev 2 hh.symm,
     hind 0 1 (by decide), hind 0 2 (by decide), hind 1 2 (by decide)⟩
  intro p q hpq
  fin_cases p <;> fin_cases q <;> simp_all [hv.eq_iff, cprev_ne_self]
/-! ## 7. One more `P5` template: `x - c i - c (i+1) - z - c (i+3)` -/

/-- A `P5` from two outside vertices `x`, `z` and cycle vertices `c i`, `c (i+1)`, `c (i+3)`:
`x - c i - c (i+1) - z - c (i+3)`. -/
lemma injective_opposite {c : Fin 5 → α} (hc : Function.Injective c) {x z : α}
    (hx : ∀ j, x ≠ c j) (hz : ∀ j, z ≠ c j) (hxz : x ≠ z) (i : Fin 5) :
    Function.Injective ![x, c i, c (csucc i), z, c (csucc (csucc (csucc i)))] := by
  have hx' : ∀ j, c j ≠ x := fun j => (hx j).symm
  have hz' : ∀ j, c j ≠ z := fun j => (hz j).symm
  have h1 : ∀ i : Fin 5, i ≠ csucc i := fun i => (csucc_ne_self i).symm
  have h2 : ∀ i : Fin 5, i ≠ csucc (csucc (csucc i)) := fun i => (csucc_three_ne_self i).symm
  have h3 : ∀ i : Fin 5, csucc i ≠ csucc (csucc (csucc i)) := fun i => (csucc_three_ne_succ i).symm
  intro p q hpq
  fin_cases p <;> fin_cases q <;>
    simp_all [hc.eq_iff, csucc_ne_self, h1, csucc_sq_ne_self, csucc_three_ne_self, h2,
      csucc_sq_ne_succ, csucc_three_ne_succ, h3, csucc_three_ne_sq]

lemma false_of_masks_opposite {G : SimpleGraph α} (hp5 : P5Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {x z : α} (hx : x ∉ Finset.univ.image c) (hz : z ∉ Finset.univ.image c) (hxz : x ≠ z)
    (hxz' : ¬ G.Adj x z) {i : Fin 5}
    (hxa : i ∈ maskOf G c x) (hxb : csucc i ∉ maskOf G c x)
    (hxd : csucc (csucc (csucc i)) ∉ maskOf G c x)
    (hza : i ∉ maskOf G c z) (hzb : csucc i ∈ maskOf G c z)
    (hzd : csucc (csucc (csucc i)) ∈ maskOf G c z) : False := by
  have hxC : ∀ j, x ≠ c j := fun j h => hx (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hzC : ∀ j, z ≠ c j := fun j h => hz (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hinj := injective_opposite hc hxC hzC hxz i
  refine hp5 x (c i) (c (csucc i)) z (c (csucc (csucc (csucc i))))
    ⟨hinj, mem_maskOf.mp hxa,
     adj_c_c_of_adj hcyc (cycleGraph_five_adj_csucc i),
     (mem_maskOf.mp hzb).symm,
     mem_maskOf.mp hzd,
     fun h => (not_mem_maskOf.mp hxb) h, hxz',
     fun h => (not_mem_maskOf.mp hxd) h,
     fun h => (not_mem_maskOf.mp hza) h.symm,
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide),
     not_adj_c_c_of_not_adj hcyc (by fin_cases i <;> decide)⟩

/-! ## 8. The finite mask cores of Lemma B -/

section MaskCore

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- `K2`: two masks meeting at a distance-`2` index are comparable. -/
abbrev MaskK2 (A : Fin 5 → Finset β) : Prop :=
  ∀ a b : Fin 5, b = csucc (csucc a) → (A a ∩ A b).Nonempty → A a ⊆ A b ∨ A b ⊆ A a

/-- `K3`: at most one vertex adjacent to `c a` is missed by both `c (a-1)` and `c (a+1)`. -/
abbrev MaskK3 (A : Fin 5 → Finset β) : Prop :=
  ∀ a : Fin 5, (A a \ (A (cprev a) ∪ A (csucc a))).card ≤ 1

/-- `K3b`: at most two vertices adjacent to `c a` are missed by `c (a-1)` (`c (a+1)`). -/
abbrev MaskK3b (A : Fin 5 → Finset β) : Prop :=
  ∀ a : Fin 5, (A a \ A (cprev a)).card ≤ 2 ∧ (A a \ A (csucc a)).card ≤ 2

/-- `T5`: four consecutive cycle vertices plus one outside neighbour. -/
abbrev MaskT5 (A : Fin 5 → Finset β) : Prop :=
  ∀ a : Fin 5, A (csucc (csucc (csucc a))) ⊆ A a ∪ A (csucc a) ∪ A (csucc (csucc a))

/-- `T4`: three consecutive cycle vertices plus two outside neighbours at the ends. -/
abbrev MaskT4 (A : Fin 5 → Finset β) : Prop :=
  ∀ a : Fin 5, A a ⊆ A (csucc a) ∪ A (csucc (csucc a)) ∨
    A (csucc (csucc a)) ⊆ A a ∪ A (csucc a)

/-- `Tn1`: the `P5` template `x - c a - c (a+1) - z - c (a+3)`. -/
abbrev MaskTn1 (A : Fin 5 → Finset β) : Prop :=
  ∀ a : Fin 5, A a ⊆ A (csucc a) ∪ A (csucc (csucc (csucc a))) ∨
    A (csucc a) ⊆ A a ∪ A (csucc (csucc (csucc a)))

/-- The common mask-level constraints of Lemma B. -/
abbrev MaskAll (A : Fin 5 → Finset β) : Prop :=
  MaskK2 A ∧ MaskK3 A ∧ MaskK3b A ∧ MaskT5 A ∧ MaskT4 A ∧ MaskTn1 A

end MaskCore

/-! ## 9. Lemma B: independent-set setup -/

/-- Any three vertices of `C5` contain an adjacent pair. -/
lemma exists_adj_pair_of_three {S : Finset (Fin 5)} (h3 : 3 ≤ S.card) :
    ∃ i ∈ S, ∃ j ∈ S, (cycleGraph 5).Adj i j := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hTcard
  have key : ∀ a b d : Fin 5, a ≠ b → a ≠ d → b ≠ d →
      (cycleGraph 5).Adj a b ∨ (cycleGraph 5).Adj a d ∨ (cycleGraph 5).Adj b d := by
    decide
  rcases key a b d hab had hbd with h | h | h
  · exact ⟨a, hTS (by simp), b, hTS (by simp), h⟩
  · exact ⟨a, hTS (by simp), d, hTS (by simp), h⟩
  · exact ⟨b, hTS (by simp), d, hTS (by simp), h⟩

/-- An independent set meets the vertex set of an induced `C5` in at most two vertices. -/
lemma card_inter_le_two {G : SimpleGraph α} {c : Fin 5 → α} (hc : Function.Injective c)
    (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {I : Finset α} (hI : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b) :
    (I ∩ Finset.univ.image c).card ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ (I ∩ Finset.univ.image c).card := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq h3
  have hTI : T ⊆ I := fun x hx => (Finset.mem_inter.mp (hTS hx)).1
  have hTC : T ⊆ Finset.univ.image c := fun x hx => (Finset.mem_inter.mp (hTS hx)).2
  obtain ⟨t1, t2, t3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hTcard
  obtain ⟨i1, rfl⟩ : ∃ i, c i = t1 := mem_image_univ_iff.mp (hTC (by simp))
  obtain ⟨i2, rfl⟩ : ∃ i, c i = t2 := mem_image_univ_iff.mp (hTC (by simp))
  obtain ⟨i3, rfl⟩ : ∃ i, c i = t3 := mem_image_univ_iff.mp (hTC (by simp))
  have hi12 : i1 ≠ i2 := fun h => h12 (by rw [h])
  have hi13 : i1 ≠ i3 := fun h => h13 (by rw [h])
  have hi23 : i2 ≠ i3 := fun h => h23 (by rw [h])
  have key : ∀ a b d : Fin 5, a ≠ b → a ≠ d → b ≠ d →
      (cycleGraph 5).Adj a b ∨ (cycleGraph 5).Adj a d ∨ (cycleGraph 5).Adj b d := by
    decide
  rcases key i1 i2 i3 hi12 hi13 hi23 with hadj | hadj | hadj
  · exact hI _ (hTI (by simp)) _ (hTI (by simp)) (hc.ne hadj.ne) ((hcyc _ _).mpr hadj)
  · exact hI _ (hTI (by simp)) _ (hTI (by simp)) (hc.ne hadj.ne) ((hcyc _ _).mpr hadj)
  · exact hI _ (hTI (by simp)) _ (hTI (by simp)) (hc.ne hadj.ne) ((hcyc _ _).mpr hadj)

/-! ## 10. The three-mask lemma `L3` -/

lemma csucc_sq_ne_three (i : Fin 5) : csucc (csucc i) ≠ csucc (csucc (csucc i)) :=
  fun h => csucc_ne_self (csucc i) (csucc_injective (a₁ := csucc i) (a₂ := csucc (csucc i)) h).symm

/-- A mask contained in an adjacent pair, with at least two elements, is that pair. -/
lemma eq_pair_of_subset {M : Finset (Fin 5)} {u w : Fin 5} (h : M ⊆ {u, w})
    (huw : (cycleGraph 5).Adj u w) (h2 : 2 ≤ M.card) : M = {u, w} := by
  have hcard : M.card ≤ 2 := by
    have hle := Finset.card_le_card h
    rwa [Finset.card_pair huw.ne] at hle
  refine Finset.eq_of_subset_of_card_le h ?_
  rw [Finset.card_pair huw.ne]
  omega

/-- An admissible mask that avoids `c a` meets `c (a+1)` or `c (a-1)`. -/
lemma admissible_meets_succ_or_pred {M : Finset (Fin 5)} (hM : AdmissibleMask M) {a : Fin 5}
    (ha : a ∉ M) : csucc a ∈ M ∨ cprev a ∈ M := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hne : ∀ x ∈ M, x ≠ a ∧ x ≠ csucc a ∧ x ≠ cprev a := fun x hx =>
    ⟨fun hh => ha (hh ▸ hx), fun hh => h1 (hh ▸ hx), fun hh => h2 (hh ▸ hx)⟩
  have hsub : M ⊆ {csucc (csucc a), csucc (csucc (csucc a))} := by
    intro x hx
    obtain ⟨h0, h1', h2'⟩ := hne x hx
    fin_cases a <;> fin_cases x <;> simp_all [csucc, cprev]
  have hMeq : M = {csucc (csucc a), csucc (csucc (csucc a))} :=
    eq_pair_of_subset hsub (cycleGraph_five_adj_csucc _) hM.1
  exact hM.2 ⟨_, _, cycleGraph_five_adj_csucc _, hMeq⟩

/-- An admissible mask meeting `c (a+1)` and avoiding `c a`, `c (a-1)` also meets `c (a+3)`. -/
lemma admissible_meets_three {M : Finset (Fin 5)} (hM : AdmissibleMask M) {a : Fin 5}
    (ha : a ∉ M) (hp : cprev a ∉ M) (hs : csucc a ∈ M) :
    csucc (csucc (csucc a)) ∈ M := by
  by_contra h3
  have hne : ∀ x ∈ M, x ≠ a ∧ x ≠ cprev a := fun x hx =>
    ⟨fun hh => ha (hh ▸ hx), fun hh => hp (hh ▸ hx)⟩
  have hsub : M ⊆ {csucc a, csucc (csucc a)} := by
    intro x hx
    obtain ⟨h0, h1'⟩ := hne x hx
    fin_cases a <;> fin_cases x <;> simp_all [csucc, cprev]
  have hMeq : M = {csucc a, csucc (csucc a)} :=
    eq_pair_of_subset hsub (cycleGraph_five_adj_csucc (csucc a)) hM.1
  exact hM.2 ⟨_, _, cycleGraph_five_adj_csucc (csucc a), hMeq⟩

/-- An admissible mask meeting `c (a-1)` and avoiding `c a`, `c (a+1)` also meets `c (a+2)`. -/
lemma admissible_meets_two {M : Finset (Fin 5)} (hM : AdmissibleMask M) {a : Fin 5}
    (ha : a ∉ M) (hs : csucc a ∉ M) (hp : cprev a ∈ M) :
    csucc (csucc a) ∈ M := by
  by_contra h2
  have hne : ∀ x ∈ M, x ≠ a ∧ x ≠ csucc a := fun x hx =>
    ⟨fun hh => ha (hh ▸ hx), fun hh => hs (hh ▸ hx)⟩
  have hsub : M ⊆ {csucc (csucc (csucc a)), csucc (csucc (csucc (csucc a)))} := by
    intro x hx
    obtain ⟨h0, h1'⟩ := hne x hx
    fin_cases a <;> fin_cases x <;> simp_all [csucc, cprev]
  have hMeq : M = {csucc (csucc (csucc a)), csucc (csucc (csucc (csucc a)))} :=
    eq_pair_of_subset hsub (cycleGraph_five_adj_csucc _) hM.1
  exact hM.2 ⟨_, _, cycleGraph_five_adj_csucc _, hMeq⟩

/-- Three outside vertices, all adjacent to `c i` and all non-adjacent to `c i'` (where
`c i` is adjacent to `c i'`), give an induced `K_{1,4}` centred at `c i`. -/
lemma false_of_three_masks_same {G : SimpleGraph α} (hk14 : K14Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {v : Fin 3 → α} (hv : Function.Injective v)
    (hvc : ∀ k, v k ∉ Finset.univ.image c)
    (hind : ∀ k l, k ≠ l → ¬ G.Adj (v k) (v l)) {i i' : Fin 5}
    (hii' : (cycleGraph 5).Adj i i')
    (h : ∀ k, G.Adj (v k) (c i)) (h' : ∀ k, ¬ G.Adj (v k) (c i')) : False := by
  have hne : i ≠ i' := hii'.ne
  have hvc' : ∀ k l, v k ≠ c l := fun k l hkl =>
    hvc k (mem_image_univ_iff.mpr ⟨l, hkl.symm⟩)
  refine hk14 (c i) (c i') (v 0) (v 1) (v 2)
    ⟨?_, adj_c_c_of_adj hcyc hii', (h 0).symm, (h 1).symm, (h 2).symm,
     fun hh => h' 0 hh.symm, fun hh => h' 1 hh.symm, fun hh => h' 2 hh.symm,
     hind 0 1 (by decide), hind 0 2 (by decide), hind 1 2 (by decide)⟩
  intro p q hpq
  fin_cases p <;> fin_cases q <;> simp_all [hv.eq_iff, hne.symm]

/-- Mixed template A: `c (a+1) - x - c (a+3) - c (a-1) - y`.  (This also covers the
`X = {a+1,a+2,a+3}`, `Y = {a+2,a+4}` case, so no separate template C is needed.) -/
lemma false_of_masks_mixed_A {G : SimpleGraph α} (hp5 : P5Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {x y : α} (hx : x ∉ Finset.univ.image c) (hy : y ∉ Finset.univ.image c)
    (hxy : x ≠ y) (hxy' : ¬ G.Adj x y) {a : Fin 5}
    (h1 : csucc a ∈ maskOf G c x) (h3 : csucc (csucc (csucc a)) ∈ maskOf G c x)
    (h4 : cprev a ∉ maskOf G c x)
    (h2' : csucc (csucc a) ∈ maskOf G c y)
    (h4' : cprev a ∈ maskOf G c y)
    (h1' : csucc a ∉ maskOf G c y) (h3' : csucc (csucc (csucc a)) ∉ maskOf G c y) : False := by
  have hxC : ∀ j, x ≠ c j := fun j h => hx (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hyC : ∀ j, y ≠ c j := fun j h => hy (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hinj : Function.Injective
      ![c (csucc a), x, c (csucc (csucc (csucc a))), c (cprev a), y] :=
    injective_five
      ((hxC _).symm)
      (fun h => absurd (hc h) (by fin_cases a <;> decide))
      (fun h => absurd (hc h) (by fin_cases a <;> decide))
      ((hyC _).symm)
      (hxC _) (hxC _) hxy
      (fun h => absurd (hc h) (by fin_cases a <;> decide))
      ((hyC _).symm)
      ((hyC _).symm)
  refine hp5 (c (csucc a)) x (c (csucc (csucc (csucc a)))) (c (cprev a)) y
    ⟨hinj, (mem_maskOf.mp h1).symm, mem_maskOf.mp h3,
     adj_c_c_of_adj hcyc (by fin_cases a <;> decide),
     (mem_maskOf.mp h4').symm,
     not_adj_c_c_of_not_adj hcyc (by fin_cases a <;> decide),
     not_adj_c_c_of_not_adj hcyc (by fin_cases a <;> decide),
     fun hh => (not_mem_maskOf.mp h1') hh.symm,
     not_mem_maskOf.mp h4,
     hxy',
     fun hh => (not_mem_maskOf.mp h3') hh.symm⟩

/-- Mixed template B: `c a - c (a+1) - x - c (a+3) - y`. -/
lemma false_of_masks_mixed_B {G : SimpleGraph α} (hp5 : P5Free G) {c : Fin 5 → α}
    (hc : Function.Injective c) (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {x y : α} (hx : x ∉ Finset.univ.image c) (hy : y ∉ Finset.univ.image c)
    (hxy : x ≠ y) (hxy' : ¬ G.Adj x y) {a : Fin 5}
    (h1 : csucc a ∈ maskOf G c x) (h3 : csucc (csucc (csucc a)) ∈ maskOf G c x)
    (h0 : a ∉ maskOf G c x)
    (h3' : csucc (csucc (csucc a)) ∈ maskOf G c y)
    (h0' : a ∉ maskOf G c y) (h1' : csucc a ∉ maskOf G c y) : False := by
  have hxC : ∀ j, x ≠ c j := fun j h => hx (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hyC : ∀ j, y ≠ c j := fun j h => hy (mem_image_univ_iff.mpr ⟨j, h.symm⟩)
  have hinj : Function.Injective ![c a, c (csucc a), x, c (csucc (csucc (csucc a))), y] :=
    injective_five
      (fun h => absurd (hc h) (by fin_cases a <;> decide))
      ((hxC _).symm)
      (fun h => absurd (hc h) (by fin_cases a <;> decide))
      ((hyC _).symm)
      ((hxC _).symm)
      (fun h => absurd (hc h) (by fin_cases a <;> decide))
      ((hyC _).symm)
      (hxC _) hxy
      ((hyC _).symm)
  refine hp5 (c a) (c (csucc a)) x (c (csucc (csucc (csucc a)))) y
    ⟨hinj, adj_c_c_of_adj hcyc (cycleGraph_five_adj_csucc a),
     (mem_maskOf.mp h1).symm, mem_maskOf.mp h3, (mem_maskOf.mp h3').symm,
     fun hh => (not_mem_maskOf.mp h0) hh.symm,
     not_adj_c_c_of_not_adj hcyc (by fin_cases a <;> decide),
     fun hh => (not_mem_maskOf.mp h0') hh.symm,
     not_adj_c_c_of_not_adj hcyc (by fin_cases a <;> decide),
     fun hh => (not_mem_maskOf.mp h1') hh.symm,
     hxy'⟩

/-- **L3**: three pairwise non-adjacent outside vertices with admissible masks cannot all be
non-adjacent to the same cycle vertex `c a`. -/
lemma false_of_three_masks_avoid {G : SimpleGraph α} (hp5 : P5Free G) (hk14 : K14Free G)
    {c : Fin 5 → α} (hc : Function.Injective c)
    (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    {v : Fin 3 → α} (hv : Function.Injective v)
    (hvc : ∀ k, v k ∉ Finset.univ.image c)
    (hind : ∀ k l, k ≠ l → ¬ G.Adj (v k) (v l))
    (hM : ∀ k, AdmissibleMask (maskOf G c (v k)))
    {a : Fin 5} (ha : ∀ k, a ∉ maskOf G c (v k)) : False := by
  have hmeet : ∀ k, csucc a ∈ maskOf G c (v k) ∨ cprev a ∈ maskOf G c (v k) :=
    fun k => admissible_meets_succ_or_pred (hM k) (ha k)
  by_cases hP : ∀ k, csucc a ∈ maskOf G c (v k)
  · exact false_of_three_masks_same (i := csucc a) (i' := a) hk14 hc hcyc hv hvc hind
      (by fin_cases a <;> decide) (fun k => mem_maskOf.mp (hP k))
      (fun k => not_mem_maskOf.mp (ha k))
  by_cases hQ : ∀ k, cprev a ∈ maskOf G c (v k)
  · exact false_of_three_masks_same (i := cprev a) (i' := a) hk14 hc hcyc hv hvc hind
      (by fin_cases a <;> decide) (fun k => mem_maskOf.mp (hQ k))
      (fun k => not_mem_maskOf.mp (ha k))
  push Not at hP hQ
  obtain ⟨k1, hk1⟩ := hP
  obtain ⟨k2, hk2⟩ := hQ
  have hp1 : cprev a ∈ maskOf G c (v k1) := (hmeet k1).resolve_left hk1
  have hs2 : csucc a ∈ maskOf G c (v k2) := (hmeet k2).resolve_right hk2
  have h3x : csucc (csucc (csucc a)) ∈ maskOf G c (v k2) :=
    admissible_meets_three (hM k2) (ha k2) hk2 hs2
  have h2y : csucc (csucc a) ∈ maskOf G c (v k1) :=
    admissible_meets_two (hM k1) (ha k1) hk1 hp1
  have hk12 : k2 ≠ k1 := by
    intro h
    rw [h] at hk2
    rcases hmeet k1 with hh | hh
    · exact hk1 hh
    · exact hk2 hh
  have hxy' : ¬ G.Adj (v k2) (v k1) := hind k2 k1 hk12
  have hxyne : v k2 ≠ v k1 := fun h => hk12 (hv h)
  by_cases hy3 : csucc (csucc (csucc a)) ∈ maskOf G c (v k1)
  · exact false_of_masks_mixed_B hp5 hc hcyc (hvc k2) (hvc k1) hxyne hxy' hs2 h3x (ha k2)
      hy3 (ha k1) hk1
  · exact false_of_masks_mixed_A hp5 hc hcyc (hvc k2) (hvc k1) hxyne hxy' hs2 h3x hk2 h2y hp1
      hk1 hy3

/-! ## 11. Lemma B: setup and the case `|I ∩ C| = 2` -/

/-- Enumerate a `Finset` of known cardinality by `Fin n`. -/
lemma exists_fin_enum (s : Finset α) (n : ℕ) (h : s.card = n) :
    ∃ v : Fin n → α, Function.Injective v ∧ (∀ k, v k ∈ s) ∧ ∀ x ∈ s, ∃ k, v k = x := by
  classical
  let e : ↥s ≃ Fin n := Fintype.equivOfCardEq (by simp [h])
  refine ⟨fun k => (e.symm k : α), ?_, ?_, ?_⟩
  · intro k l hkl
    exact e.symm.injective (Subtype.ext hkl)
  · intro k
    exact (e.symm k).2
  · intro x hx
    exact ⟨e ⟨x, hx⟩, by simp⟩

/-- A vertex outside a dominating `C5` has a nonempty mask. -/
lemma maskOf_nonempty_of_dominating {G : SimpleGraph α} {c : Fin 5 → α}
    (hdom : IsDominating G (Finset.univ.image c)) {x : α} (hx : x ∉ Finset.univ.image c) :
    (maskOf G c x).Nonempty := by
  rcases hdom x with h | ⟨d, hd, hadj⟩
  · exact absurd h hx
  · obtain ⟨i, rfl⟩ := mem_image_univ_iff.mp hd
    exact ⟨i, mem_maskOf.mpr hadj⟩

/-- On a `C5`, two distinct non-adjacent vertices have a common neighbour. -/
lemma exists_common_neighbor {i j : Fin 5} (hne : i ≠ j) (hij : ¬ (cycleGraph 5).Adj i j) :
    ∃ k, (cycleGraph 5).Adj k i ∧ (cycleGraph 5).Adj k j := by
  revert j
  fin_cases i <;> intro j <;> fin_cases j <;> simp_all [cycleGraph] <;> decide

/-- On a `C5`, if `k` is adjacent to two distinct vertices `i`, `j`, then `{i,j} = {k-1, k+1}`. -/
lemma pair_eq_of_adj_adj {i j k : Fin 5} (hi : (cycleGraph 5).Adj k i)
    (hj : (cycleGraph 5).Adj k j) (hne : i ≠ j) :
    ({i, j} : Finset (Fin 5)) = {cprev k, csucc k} := by
  revert i j
  fin_cases k <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp_all [cprev, csucc, cycleGraph] <;> decide

/-- A mask that is admissible and misses two vertices adjacent to `k` contains `k`. -/
lemma mem_of_admissible_of_subset {M : Finset (Fin 5)} {i j k : Fin 5}
    (hadm : AdmissibleMask M) (hi : i ∉ M) (hj : j ∉ M)
    (hik : (cycleGraph 5).Adj i k) (hjk : (cycleGraph 5).Adj j k) (hij : i ≠ j) : k ∈ M := by
  by_contra hk
  have hpair : ({i, j} : Finset (Fin 5)) = {cprev k, csucc k} :=
    pair_eq_of_adj_adj hik.symm hjk.symm hij
  have hsub : M ⊆ {csucc (csucc k), csucc (csucc (csucc k))} := by
    intro x hx
    have hxi : x ≠ i := fun h => hi (h ▸ hx)
    have hxj : x ≠ j := fun h => hj (h ▸ hx)
    have hxk : x ≠ k := fun h => hk (h ▸ hx)
    have hxk' : x ∉ ({i, j} : Finset (Fin 5)) := by simp [hxi, hxj]
    rw [hpair] at hxk'
    fin_cases k <;> fin_cases x <;> simp_all [cprev, csucc]
  have hMeq : M = {csucc (csucc k), csucc (csucc (csucc k))} :=
    eq_pair_of_subset hsub (cycleGraph_five_adj_csucc _) hadm.1
  exact hadm.2 ⟨_, _, cycleGraph_five_adj_csucc _, hMeq⟩

/-- Lemma B, case `|I ∩ C| = 2`: two outside vertices and two non-adjacent cycle
vertices. -/
lemma false_of_two_mask_two_cycle {G : SimpleGraph α} (hp5 : P5Free G) (hk14 : K14Free G)
    {c : Fin 5 → α} (hc : Function.Injective c)
    (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    (hdom : IsDominating G (Finset.univ.image c))
    {v : Fin 2 → α} (hv : Function.Injective v)
    (hvc : ∀ k, v k ∉ Finset.univ.image c)
    (hind : ∀ k l, k ≠ l → ¬ G.Adj (v k) (v l))
    {i i' : Fin 5} (hne : i ≠ i') (hii' : ¬ (cycleGraph 5).Adj i i')
    (hi : ∀ k, i ∉ maskOf G c (v k)) (hi' : ∀ k, i' ∉ maskOf G c (v k)) : False := by
  have hM : ∀ k, AdmissibleMask (maskOf G c (v k)) := fun k =>
    admissibleMask_maskOf hp5 hc hcyc (hvc k) (maskOf_nonempty_of_dominating hdom (hvc k))
  obtain ⟨m, hm1, hm2⟩ := exists_common_neighbor hne hii'
  have hpair : ({i, i'} : Finset (Fin 5)) = {cprev m, csucc m} :=
    pair_eq_of_adj_adj hm1 hm2 hne
  have hmask : ∀ k, m ∈ maskOf G c (v k) :=
    fun k => mem_of_admissible_of_subset (hM k) (hi k) (hi' k) hm1.symm hm2.symm hne
  have hmiss : ∀ k, cprev m ∉ maskOf G c (v k) ∧ csucc m ∉ maskOf G c (v k) := by
    intro k
    have key : ∀ y : Fin 5, y ∈ ({i, i'} : Finset (Fin 5)) → y ∉ maskOf G c (v k) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]; exact hi k
      · rw [Finset.mem_singleton.mp h]; exact hi' k
    exact ⟨key _ (by rw [hpair]; simp), key _ (by rw [hpair]; simp)⟩
  exact false_of_two_masks_avoid_pair hk14 hc hcyc (hvc 0) (hvc 1)
    (hv.ne (by decide)) (fun h => hind 0 1 (by decide) h) (hmask 0) (hmask 1)
    (hmiss 0).1 (hmiss 0).2 (hmiss 1).1 (hmiss 1).2

/-- Lemma B, case `|I ∩ C| = 1`: one cycle vertex and three outside vertices. -/
lemma false_of_three_mask_one_cycle {G : SimpleGraph α} (hp5 : P5Free G) (hk14 : K14Free G)
    {c : Fin 5 → α} (hc : Function.Injective c)
    (hcyc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j)
    (hdom : IsDominating G (Finset.univ.image c))
    {v : Fin 3 → α} (hv : Function.Injective v)
    (hvc : ∀ k, v k ∉ Finset.univ.image c)
    (hind : ∀ k l, k ≠ l → ¬ G.Adj (v k) (v l))
    {i : Fin 5} (hi : ∀ k, i ∉ maskOf G c (v k)) : False :=
  false_of_three_masks_avoid hp5 hk14 hc hcyc hv hvc hind
    (fun k => admissibleMask_maskOf hp5 hc hcyc (hvc k)
      (maskOf_nonempty_of_dominating hdom (hvc k))) hi

/-- Maximality of `|I ∩ C|` among independent `4`-sets: a cycle vertex `c` outside `I`
with no neighbour in `I ∩ C` has at least two neighbours in `I`. -/
lemma two_le_card_of_max {G : SimpleGraph α} {C I : Finset α}
    (hIcard : I.card = 4)
    (hIind : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b)
    (hmax : ∀ J : Finset α, J.card = 4 →
      (∀ a ∈ J, ∀ b ∈ J, a ≠ b → ¬ G.Adj a b) → (J ∩ C).card ≤ (I ∩ C).card)
    (hIC : (I ∩ C).card ≤ 2)
    {c : α} (hcC : c ∈ C) (hcI : c ∉ I)
    (hcS : ∀ y ∈ I ∩ C, ¬ G.Adj y c) :
    ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ G.Adj x c ∧ G.Adj y c := by
  classical
  have hIC' : (I \ C).card = 4 - (I ∩ C).card := by
    have h := Finset.card_sdiff_add_card_inter I C
    omega
  have hdiff : (I \ C).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hIC'
    simp at hIC'
    omega
  obtain ⟨x0, hx0⟩ := hdiff
  have hx0I : x0 ∈ I := (Finset.mem_sdiff.mp hx0).1
  have hx0C : x0 ∉ C := (Finset.mem_sdiff.mp hx0).2
  by_contra hconcl
  have hle : (I.filter (fun x => G.Adj x c)).card ≤ 1 := by
    by_contra h2
    push Not at h2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    exact hconcl ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1, hab,
      (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
  obtain ⟨x, hxI, hxall, hxnotC⟩ : ∃ x ∈ I, (∀ y ∈ I, G.Adj y c → y = x) ∧ x ∉ C := by
    rcases Finset.eq_empty_or_nonempty (I.filter (fun x => G.Adj x c)) with h0 | ⟨x, hx⟩
    · exact ⟨x0, hx0I, fun y hy hadj => absurd (Finset.mem_filter.mpr ⟨hy, hadj⟩)
        (by rw [h0]; exact Finset.notMem_empty _), hx0C⟩
    · have h1 : (I.filter (fun x => G.Adj x c)).card = 1 := by
        have hpos : 0 < (I.filter (fun x => G.Adj x c)).card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp h1
      have hx'x : x' ∈ I.filter (fun x => G.Adj x c) := by rw [hx']; simp
      refine ⟨x', (Finset.mem_filter.mp hx'x).1, fun y hy hadj => ?_, fun hxC => ?_⟩
      · have hy' : y ∈ I.filter (fun x => G.Adj x c) := Finset.mem_filter.mpr ⟨hy, hadj⟩
        rw [hx'] at hy'
        exact Finset.mem_singleton.mp hy'
      · exact hcS x' (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx'x).1, hxC⟩)
          (Finset.mem_filter.mp hx'x).2
  have hJcard : (insert c (I.erase x)).card = 4 := by
    rw [Finset.card_insert_of_notMem (show c ∉ I.erase x from fun h => hcI (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hxI, hIcard]
  have hJind : ∀ a ∈ insert c (I.erase x), ∀ b ∈ insert c (I.erase x), a ≠ b → ¬ G.Adj a b := by
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · intro hadj
      have hbx : b = x := hxall b (Finset.mem_of_mem_erase hb) hadj.symm
      exact (Finset.ne_of_mem_erase hb) hbx
    · intro hadj
      have hax : a = x := hxall a (Finset.mem_of_mem_erase ha) hadj
      exact (Finset.ne_of_mem_erase ha) hax
    · exact hIind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
  have hJmax := hmax (insert c (I.erase x)) hJcard hJind
  have hcinter : ((insert c (I.erase x)) ∩ C).card = (I.erase x ∩ C).card + 1 := by
    rw [Finset.insert_inter_of_mem hcC, Finset.card_insert_of_notMem]
    exact fun h => hcI (Finset.mem_of_mem_erase (Finset.mem_inter.mp h).1)
  have hsub : I ∩ C ⊆ insert x (I.erase x ∩ C) := by
    intro y hy
    obtain ⟨hyI, hyC⟩ := Finset.mem_inter.mp hy
    by_cases h : y = x
    · rw [h]; simp
    · rw [Finset.mem_insert]
      right
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨h, hyI⟩, hyC⟩
  have herase : (I.erase x ∩ C) = I ∩ C := by
    rw [Finset.erase_eq]
    ext y
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hyI, hyx⟩, hyC⟩
      exact ⟨hyI, hyC⟩
    · rintro ⟨hyI, hyC⟩
      exact ⟨⟨hyI, fun h => hxnotC (h ▸ hyC)⟩, hyC⟩
  have herase' : (I.erase x ∩ C).card = (I ∩ C).card := by rw [herase]
  have hle2 : (I ∩ C).card ≤ (I.erase x ∩ C).card + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 : (insert x (I.erase x ∩ C)).card = (I.erase x ∩ C).card + 1 := by
      rw [Finset.card_insert_of_notMem (show x ∉ I.erase x ∩ C from fun h =>
        (Finset.notMem_erase x I) (Finset.mem_inter.mp h).1)]
    omega
  omega

end ProofGen.Conjecture199
