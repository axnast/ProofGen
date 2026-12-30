import ProofGen.Conjecture199.Conjecture199GapEx1Tight
import ProofGen.Conjecture199.Conjecture199GapEx1PrimeClosed
import ProofGen.Conjecture199.Conjecture199GapEx1TreeBound

/-!
# WOWII Conjecture 199 — A.3: Unified `GapEx1` Tight & Tree-Bound Master (Module #288)

Packages the verified `GapEx1` tight-case, Hall-bottleneck, and `κ`-parametrized
tree-bound theorems into one single clean import for A.3:

1. **`star_bound_of_tree_le_kappa_add_two`**:
   Under `TreeLe G (κ + 2)`, any vertex `r` has at most `κ + 1` neighbors inside
   any independent set `A` disjoint from `{r}`.
2. **`double_star_bound_of_tree_le_kappa_add_two`**:
   Under `TreeLe G (κ + 2)`, for any edge `r₁ ~ r₂` and disjoint private
   independent sets `A₁, A₂`, **`A₁.card + A₂.card ≤ κ`**!
3. **`tight_no_bottleneck_under_excess_le_one`**:
   Re-export of `no_tight_bottleneck_of_excess_le_one`.
4. **`tight_extBip_alt_ham_path`**:
   Re-export of `tight_bip_alt_ham_path`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1Master

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1Tight
open ProofGen.Conjecture199.GapEx1PrimeClosed

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General `κ` star bound under `TreeLe G (κ + 2)` (Module #288):**
Any vertex `r` has at most `κ + 1` pairwise non-adjacent neighbors. -/
theorem star_bound_of_tree_le_kappa_add_two {G : SimpleGraph V} {κ : ℕ}
    (htree : TreeLe G (κ + 2)) {r : V} {A : Finset V}
    (hrA : r ∉ A) (hA_indep : G.IsIndepSet (A : Set V))
    (hr_adj : ∀ a ∈ A, G.Adj r a) :
    A.card ≤ κ + 1 := by
  have h := card_indep_nbrs_le_of_tree_le htree hrA hA_indep hr_adj
  omega

/-- **General `κ` double-star bound under `TreeLe G (κ + 2)` (Module #288):**
For any edge `r₁ ~ r₂` and disjoint private independent sets `A₁, A₂`,
**`A₁.card + A₂.card ≤ κ`**. -/
theorem double_star_bound_of_tree_le_kappa_add_two {G : SimpleGraph V} {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {r₁ r₂ : V} (hr12 : G.Adj r₁ r₂)
    {A₁ A₂ : Finset V}
    (hdisjA : Disjoint A₁ A₂)
    (hr₁_not : r₁ ∉ A₁ ∪ A₂) (hr₂_not : r₂ ∉ A₁ ∪ A₂)
    (hI_indep : G.IsIndepSet ((A₁ ∪ A₂ : Finset V) : Set V))
    (hA₁_r₁ : ∀ a ∈ A₁, G.Adj r₁ a)
    (hA₁_no_r₂ : ∀ a ∈ A₁, ¬ G.Adj r₂ a)
    (hA₂_r₂ : ∀ a ∈ A₂, G.Adj r₂ a)
    (hA₂_no_r₁ : ∀ a ∈ A₂, ¬ G.Adj r₁ a) :
    A₁.card + A₂.card ≤ κ := by
  have hT := double_star_is_induced_tree hr12 hdisjA hr₁_not hr₂_not
    hI_indep hA₁_r₁ hA₁_no_r₂ hA₂_r₂ hA₂_no_r₁
  have hle := htree _ hT
  have hcard : (insert r₁ (insert r₂ (A₁ ∪ A₂))).card = A₁.card + A₂.card + 2 := by
    have h1 : r₁ ∉ insert r₂ (A₁ ∪ A₂) := by simp [G.ne_of_adj hr12, hr₁_not]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hr₂_not,
        Finset.card_union_of_disjoint hdisjA]
  omega

/-- Direct re-export of `no_tight_bottleneck_of_excess_le_one`. -/
abbrev tight_no_bottleneck_under_excess_le_one := @no_tight_bottleneck_of_excess_le_one

/-- Direct re-export of `tight_bip_alt_ham_path`. -/
abbrev tight_extBip_alt_ham_path := @tight_bip_alt_ham_path

end ProofGen.Conjecture199.GapEx1Master
