module

public import ProofGen.Conjecture199.Conjecture199WallReductions

/-!
# The `R`-decomposition of induced trees, star bounds and double counting

Formalizes the structural part (Section 3.1, Lemmas A/B/C) of
`scratch\c199_w13_tree_lt_alpha_report.md`:

* `isTree_union_of_indep_leaves`: if `T` induces a tree, `L` is independent and
  disjoint from `T`, and every `i ∈ L` has a *unique* neighbour in `T`, then
  `T ∪ L` induces a tree;
* `largestInducedTreeSize_ge_of_indep_R_tree` (Lemma A/B, path form): for an
  independent set `I`, `R = V \ I` and an induced tree `T'` of `G[R]`,
  `|T'| + #{i ∈ I : |N(i) ∩ T'| = 1} ≤ tree(G)`;
* `largestInducedTreeSize_ge_star` (Lemma B, star form): for `r ∈ R`,
  `1 + |N(r) ∩ I| ≤ tree(G)` (the star `{r} ∪ N_I(r)` is an induced tree);
* `vertexConnectivity_mul_indepNum_le_card_compl_mul_tree` (Lemma C, double
  counting): if `I` is a maximum independent set of a connected graph, then
  `κ(G) * α(G) ≤ |R| * (tree(G) - 1)`.

Nothing here uses `sorry`, custom axioms, `native_decide` or `unsafe`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

open SimpleGraph ProofGen.Conjecture84
open ProofGen.Conjecture199
open ProofGen.Conjecture199.Toughness

attribute [local instance] Classical.propDecidable

namespace ProofGen.Conjecture199

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## 1. Attaching independent leaves to an induced tree -/

/-- **Leaf attachment.** Let `T` induce a tree, let `L` be independent and disjoint
from `T`, and suppose every `i ∈ L` has a unique neighbour in `T`. Then `T ∪ L`
induces a tree.

This is the constructive half of Lemma A of the W13 report: adding `i ∈ L` as a
pendant leaf (it is adjacent to exactly one vertex of the current tree and to no
other leaf) preserves "induces a tree". -/
theorem isTree_union_of_indep_leaves (G : SimpleGraph α) :
    ∀ (L T : Finset α), (G.induce (T : Set α)).IsTree →
      G.IsIndepSet (L : Set α) → Disjoint T L →
      (∀ i ∈ L, ∃! t, t ∈ T ∧ G.Adj i t) →
      (G.induce ((T ∪ L : Finset α) : Set α)).IsTree := by
  intro L
  induction L using Finset.induction_on with
  | empty =>
      intro T hT _ _ _
      rwa [Finset.union_empty]
  | insert y L hy ih =>
      intro T hT hL hd huniq
      -- the smaller independent set `L`
      have hL' : G.IsIndepSet (L : Set α) := by
        intro a ha b hb hab
        exact hL (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp ha)))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hb))) hab
      have hd' : Disjoint T L := hd.mono_right (Finset.subset_insert y L)
      have huniq' : ∀ i ∈ L, ∃! t, t ∈ T ∧ G.Adj i t := fun i hi =>
        huniq i (Finset.mem_insert_of_mem hi)
      have hT' := ih T hT hL' hd' huniq'
      -- the unique neighbour of `y` in `T`
      obtain ⟨t, ⟨htT, hyt⟩, htuniq⟩ := huniq y (Finset.mem_insert_self y L)
      have hyT : y ∉ T ∪ L := by
        intro h
        rcases Finset.mem_union.mp h with hT | hL
        · exact Finset.disjoint_left.mp hd hT (Finset.mem_insert_self y L)
        · exact hy hL
      have htTL : t ∈ T ∪ L := Finset.mem_union.mpr (Or.inl htT)
      -- `y` has no other neighbour in `T ∪ L`
      have huniq2 : ∀ w ∈ T ∪ L, G.Adj y w → w = t := by
        intro w hw hyw
        rcases Finset.mem_union.mp hw with hwT | hwL
        · exact htuniq w ⟨hwT, hyw⟩
        · exact absurd hyw (by
            have hyw' : y ≠ w := fun h => hy (h ▸ hwL)
            exact hL (Finset.mem_coe.mpr (Finset.mem_insert_self y L))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hwL)) hyw')
      have hstep := isTree_insert_leaf G hT' hyT htTL hyt huniq2
      rwa [Finset.union_insert]

/-! ## 2. The `R`-decomposition lower bound (Lemma A/B, path form) -/

/-- **The `R`-decomposition bound.** Let `I` be an independent set, `R = V \ I`, and
let `T'` be a set of vertices inducing a tree of `G[R]` (i.e. `T'` is disjoint from
`I`). Then
`|T'| + #{i ∈ I : |N(i) ∩ T'| = 1} ≤ tree(G)`.

Every `i ∈ I` with exactly one neighbour in `T'` can be attached to `T'` as a
pendant leaf, and the resulting set is an induced tree. -/
theorem largestInducedTreeSize_ge_of_indep_R_tree
    (G : SimpleGraph α) {I T' : Finset α}
    (hI : G.IsIndepSet (I : Set α))
    (hT' : (G.induce (T' : Set α)).IsTree)
    (hT'I : Disjoint T' I) :
    T'.card + (I.filter (fun i => (G.neighborFinset i ∩ T').card = 1)).card
      ≤ largestInducedTreeSize G := by
  classical
  set J : Finset α := I.filter (fun i => (G.neighborFinset i ∩ T').card = 1) with hJ
  have hJsub : J ⊆ I := by
    rw [hJ]
    exact Finset.filter_subset _ _
  -- `J` is independent, being a subset of `I`
  have hJind : G.IsIndepSet (J : Set α) := by
    intro a ha b hb hab
    exact hI (Finset.mem_coe.mpr (hJsub (Finset.mem_coe.mp ha)))
      (Finset.mem_coe.mpr (hJsub (Finset.mem_coe.mp hb))) hab
  -- `J` is disjoint from `T'`
  have hd : Disjoint T' J := by
    rw [Finset.disjoint_left]
    intro a haT haJ
    exact Finset.disjoint_left.mp hT'I haT (hJsub haJ)
  -- every `i ∈ J` has a unique neighbour in `T'`
  have huniq : ∀ i ∈ J, ∃! t, t ∈ T' ∧ G.Adj i t := by
    intro i hi
    have h1 : (G.neighborFinset i ∩ T').card = 1 := by
      rw [hJ] at hi
      exact (Finset.mem_filter.mp hi).2
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
    have htmem : t ∈ G.neighborFinset i ∩ T' := by
      rw [ht]
      exact Finset.mem_singleton_self t
    refine ⟨t, ⟨(Finset.mem_inter.mp htmem).2,
      (G.mem_neighborFinset i t).mp (Finset.mem_inter.mp htmem).1⟩, ?_⟩
    intro t' ht'
    have hmem : t' ∈ G.neighborFinset i ∩ T' :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset i t').mpr ht'.2, ht'.1⟩
    rw [ht] at hmem
    exact Finset.mem_singleton.mp hmem
  have hTree := isTree_union_of_indep_leaves G J T' hT' hJind hd huniq
  have hle := le_largestInducedTreeSize G hTree
  have hcard : (T' ∪ J).card = T'.card + J.card := Finset.card_union_of_disjoint hd
  rw [hcard] at hle
  exact hle

/-! ## 3. The star bound (Lemma B, star form) -/

/-- **Star bound.** Let `I` be independent and `r ∉ I`. Then the star with centre
`r` and leaves `N(r) ∩ I` is an induced tree, so
`1 + |N(r) ∩ I| ≤ tree(G)`.

Equivalently `1 + #{i ∈ I : r ∈ N(i)} ≤ tree(G)` (i.e. `1 + d_I(r) ≤ tree(G)`),
the bound used in Lemma C of the W13 report. -/
theorem largestInducedTreeSize_ge_star
    (G : SimpleGraph α) {I : Finset α} (hI : G.IsIndepSet (I : Set α)) {r : α} (hr : r ∉ I) :
    1 + (G.neighborFinset r ∩ I).card ≤ largestInducedTreeSize G := by
  classical
  have hsingle : (G.induce (({r} : Finset α) : Set α)).IsTree := induce_singleton_isTree G r
  have hdisj : Disjoint ({r} : Finset α) I := by
    rw [Finset.disjoint_left]
    intro a ha haI
    exact hr (Finset.mem_singleton.mp ha ▸ haI)
  have hfilter : I.filter (fun i => (G.neighborFinset i ∩ ({r} : Finset α)).card = 1)
      = G.neighborFinset r ∩ I := by
    ext i
    rw [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hiI, h1⟩
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
      have htmem : t ∈ G.neighborFinset i ∩ {r} := by
        rw [ht]
        exact Finset.mem_singleton_self t
      obtain ⟨hti, htr⟩ := Finset.mem_inter.mp htmem
      have htr' : t = r := Finset.mem_singleton.mp htr
      exact ⟨(G.mem_neighborFinset r i).mpr (htr' ▸ (G.mem_neighborFinset i t).mp hti).symm, hiI⟩
    · rintro ⟨hri, hiI⟩
      refine ⟨hiI, ?_⟩
      have hset : G.neighborFinset i ∩ ({r} : Finset α) = {r} := by
        ext x
        rw [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨-, hx⟩
          exact hx
        · intro hx
          rw [hx]
          exact ⟨(G.mem_neighborFinset i r).mpr ((G.mem_neighborFinset r i).mp hri).symm, rfl⟩
      rw [hset, Finset.card_singleton]
  have h := largestInducedTreeSize_ge_of_indep_R_tree G hI hsingle hdisj
  rw [hfilter, Finset.card_singleton] at h
  exact h

/-! ## 4. Double counting (Lemma C) -/

/-- **Double counting.** If `G` is connected and `I` is a maximum independent set,
then with `R = V \ I`
`κ(G) * α(G) ≤ |R| * (tree(G) - 1)`.

Indeed every `i ∈ I` has degree `≥ κ(G)`, so
`κ * α ≤ Σ_{i ∈ I} deg(i) = Σ_{r ∈ R} |N(r) ∩ I| ≤ |R| * (tree - 1)`,
where the last step is the star bound of Section 3. -/
theorem vertexConnectivity_mul_indepNum_le_card_compl_mul_tree
    (G : SimpleGraph α) (hconn : G.Connected)
    {I : Finset α} (hI : G.IsIndepSet (I : Set α)) (hImax : I.card = G.indepNum) :
    vertexConnectivity G * G.indepNum ≤
      (Finset.univ \ I).card * (largestInducedTreeSize G - 1) := by
  classical
  set R : Finset α := Finset.univ \ I with hR
  -- (a) every `i ∈ I` has degree at least `κ`
  have hsum1 : vertexConnectivity G * I.card ≤ ∑ i ∈ I, G.degree i := by
    calc vertexConnectivity G * I.card = ∑ _i ∈ I, vertexConnectivity G := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ I, G.degree i :=
          Finset.sum_le_sum fun i _ => vertexConnectivity_le_degree (G := G) hconn i
  -- (b) `deg(i) = |N(i) ∩ R|` because `I` is independent
  have hdeg_eq : ∑ i ∈ I, G.degree i = ∑ i ∈ I, (G.neighborFinset i ∩ R).card := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset i ⊆ R := by
      intro j hj
      have hij : i ≠ j := by
        intro h
        subst h
        exact G.irrefl ((G.mem_neighborFinset i i).mp hj)
      have hjI : j ∉ I := by
        intro hjI
        exact hI (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hjI) hij
          ((G.mem_neighborFinset i j).mp hj)
      rw [hR, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ j, hjI⟩
    rw [Finset.inter_eq_left.mpr hsub]
  -- (c) double counting the edges between `I` and `R`
  have hdc : ∑ i ∈ I, (G.neighborFinset i ∩ R).card =
      ∑ r ∈ R, (G.neighborFinset r ∩ I).card := by
    have h1 : ∀ i ∈ I, (G.neighborFinset i ∩ R).card =
        ∑ r ∈ R, if G.Adj i r then 1 else 0 := by
      intro i _
      have hset : G.neighborFinset i ∩ R = R.filter (fun r => G.Adj i r) := by
        ext r
        rw [Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun h => ⟨h.2, (G.mem_neighborFinset i r).mp h.1⟩,
          fun h => ⟨(G.mem_neighborFinset i r).mpr h.2, h.1⟩⟩
      rw [hset, Finset.card_filter]
    have h2 : ∀ r ∈ R, (∑ i ∈ I, if G.Adj i r then 1 else 0) =
        (G.neighborFinset r ∩ I).card := by
      intro r _
      have hset : G.neighborFinset r ∩ I = I.filter (fun i => G.Adj i r) := by
        ext i
        rw [Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun h => ⟨h.2, ((G.mem_neighborFinset r i).mp h.1).symm⟩,
          fun h => ⟨(G.mem_neighborFinset r i).mpr h.2.symm, h.1⟩⟩
      rw [hset, Finset.card_filter]
    calc ∑ i ∈ I, (G.neighborFinset i ∩ R).card
        = ∑ i ∈ I, ∑ r ∈ R, (if G.Adj i r then 1 else 0) :=
          Finset.sum_congr rfl h1
      _ = ∑ r ∈ R, ∑ i ∈ I, (if G.Adj i r then 1 else 0) := Finset.sum_comm
      _ = ∑ r ∈ R, (G.neighborFinset r ∩ I).card :=
          Finset.sum_congr rfl (fun r hr => h2 r hr)
  -- (d) every `|N(r) ∩ I|` is at most `tree - 1`
  have hbound : ∑ r ∈ R, (G.neighborFinset r ∩ I).card ≤
      R.card * (largestInducedTreeSize G - 1) := by
    calc ∑ r ∈ R, (G.neighborFinset r ∩ I).card
        ≤ ∑ _r ∈ R, (largestInducedTreeSize G - 1) := by
          apply Finset.sum_le_sum
          intro r hr
          have hrI : r ∉ I := fun h => (Finset.mem_sdiff.mp (hR ▸ hr)).2 h
          have := largestInducedTreeSize_ge_star G hI hrI
          omega
      _ = R.card * (largestInducedTreeSize G - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
  rw [← hImax]
  calc vertexConnectivity G * I.card
      ≤ ∑ i ∈ I, G.degree i := hsum1
    _ = ∑ i ∈ I, (G.neighborFinset i ∩ R).card := hdeg_eq
    _ = ∑ r ∈ R, (G.neighborFinset r ∩ I).card := hdc
    _ ≤ R.card * (largestInducedTreeSize G - 1) := hbound

end ProofGen.Conjecture199
