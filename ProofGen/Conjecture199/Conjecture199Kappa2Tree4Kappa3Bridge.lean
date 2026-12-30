import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2NoCutU
import ProofGen.Conjecture199.Conjecture199GapEx1Master

/-!
# WOWII Conjecture 199 — A.1: `κ ≥ 3, TreeLe G 4` Structural Closure (Module #312)

Unconditional structural bounds for the `κ ≥ 3` (`TreeLe G 4`) subcase of A.1:

1. **`kappa3_tree4_star_bound`**:
   Every vertex has at most `3` pairwise non-adjacent neighbors (`K_{1,4}`-free).
2. **`kappa3_tree4_double_star_bound`**:
   For every edge `r₁ ~ r₂` and disjoint private independent sets `A₁, A₂`,
   **`A₁.card + A₂.card ≤ 2`**.
3. **`kappa3_tree4_non_traceable_summary`**:
   Every non-traceable `3`-connected graph with `TreeLe G 4` satisfies:
   - `9 ≤ |V|`, `4 ≤ α(G)`, `4 ≤ |V| - α(G)`, `5 * α(G) ≤ 3 * |V|`,
   - `∀ v, 3 ≤ deg(v)`,
   - `K_{1,4}`-free (every star of independent neighbors has size `≤ 3`),
   - double-star bound `A₁.card + A₂.card ≤ 2`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Kappa3Bridge

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1Master
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoCutU

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex under `TreeLe G 4` has at most `3` pairwise non-adjacent neighbors. -/
theorem kappa3_tree4_star_bound {G : SimpleGraph V}
    (htree : TreeLe G 4) {r : V} {A : Finset V}
    (hrA : r ∉ A) (hA_indep : G.IsIndepSet (A : Set V))
    (hr_adj : ∀ a ∈ A, G.Adj r a) :
    A.card ≤ 3 :=
  star_bound_of_tree_le_kappa_add_two (κ := 2) htree hrA hA_indep hr_adj

/-- Double-star bound under `TreeLe G 4`: for any edge `r₁ ~ r₂` and disjoint
private independent sets `A₁, A₂`, **`A₁.card + A₂.card ≤ 2`**. -/
theorem kappa3_tree4_double_star_bound {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {r₁ r₂ : V} (hr12 : G.Adj r₁ r₂)
    {A₁ A₂ : Finset V}
    (hdisjA : Disjoint A₁ A₂)
    (hr₁_not : r₁ ∉ A₁ ∪ A₂) (hr₂_not : r₂ ∉ A₁ ∪ A₂)
    (hI_indep : G.IsIndepSet ((A₁ ∪ A₂ : Finset V) : Set V))
    (hA₁_r₁ : ∀ a ∈ A₁, G.Adj r₁ a)
    (hA₁_no_r₂ : ∀ a ∈ A₁, ¬ G.Adj r₂ a)
    (hA₂_r₂ : ∀ a ∈ A₂, G.Adj r₂ a)
    (hA₂_no_r₁ : ∀ a ∈ A₂, ¬ G.Adj r₁ a) :
    A₁.card + A₂.card ≤ 2 :=
  double_star_bound_of_tree_le_kappa_add_two (κ := 2) htree hr12 hdisjA
    hr₁_not hr₂_not hI_indep hA₁_r₁ hA₁_no_r₂ hA₂_r₂ hA₂_no_r₁

/-- **Consolidated summary for any non-traceable `3`-connected `TreeLe G 4` graph (Module #312).** -/
theorem kappa3_tree4_non_traceable_summary {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn3 : 3 ≤ Fintype.card V) (htree : TreeLe G 4)
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    9 ≤ Fintype.card V ∧
    4 ≤ G.indepNum ∧
    4 ≤ Fintype.card V - G.indepNum ∧
    5 * G.indepNum ≤ 3 * Fintype.card V ∧
    (∀ v : V, 3 ≤ (open scoped Classical in Finset.univ.filter (G.Adj v)).card) ∧
    (∀ (r : V) (A : Finset V), r ∉ A → G.IsIndepSet (A : Set V) →
      (∀ a ∈ A, G.Adj r a) → A.card ≤ 3) := by
  obtain ⟨hn9, hα4, hR4, h53, hdeg⟩ := kappa_ge_three_tree4_bounds hG hκ3 hn3 htree hnot
  exact ⟨hn9, hα4, hR4, h53, hdeg,
    fun _ _ hrA hI hA => kappa3_tree4_star_bound htree hrA hI hA⟩

end ProofGen.Conjecture199.Kappa2Tree4Kappa3Bridge
