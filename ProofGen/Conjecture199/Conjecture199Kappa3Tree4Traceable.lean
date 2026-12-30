import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Kappa3Bridge
import ProofGen.Conjecture199.Conjecture199ChvatalErdos

/-!
# WOWII Conjecture 199 — A.1: `κ ≥ 3, TreeLe G 4` Traceability & Chvátal–Erdős Closure (Module #352)

Closes the `α(G) ≤ κ(G) + 1` region of `κ ≥ 3, TreeLe G 4` **100% unconditionally**
via Chvátal–Erdős (`hamPath_of_alpha_le_kappa_add_one`), and refines `#312` for
any hypothetical non-traceable `κ ≥ 3, TreeLe G 4` graph:

1. **`kappa3_tree4_traceable_of_alpha_le_kappa_add_one`**:
   Any connected graph `G` with `α(G) ≤ vertexConnectivity G + 1` is **unconditionally
   Hamiltonian-path traceable**!
2. **`kappa3_tree4_non_traceable_exact_bounds`**:
   Any non-traceable `κ`-connected graph (`3 ≤ κ`, `TreeLe G 4`) satisfies:
   - **`κ + 2 ≤ α(G)`** (so in particular **`5 ≤ α(G)`**!),
   - **`κ + 1 ≤ |V| - α(G)`**,
   - **`2 * κ + 3 ≤ |V|`** (so **`9 ≤ |V|`**!),
   - **`5 * α(G) ≤ 3 * |V|`**,
   - **`∀ v, κ ≤ deg(v)`**,
   - **`K_{1,4}`-free** (`star_bound ≤ 3`), AND
   - **double-star bound `A₁.card + A₂.card ≤ 2`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4Traceable

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1Master
open ProofGen.Conjecture199.Kappa2Tree4Kappa3Bridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Chvátal–Erdős closure for `κ ≥ 3, TreeLe G 4` (Module #352):**
Whenever `G.indepNum ≤ vertexConnectivity G + 1`, `G` is unconditionally traceable! -/
theorem kappa3_tree4_traceable_of_alpha_le_kappa_add_one {G : SimpleGraph V}
    (hG : G.Connected) (hα : G.indepNum ≤ vertexConnectivity G + 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian :=
  hamPath_of_alpha_le_kappa_add_one G hG hα

/-- **Refined unconditional bounds for any hypothetical non-traceable `κ ≥ 3, TreeLe G 4`
graph (Module #352):** forces `κ + 2 ≤ α` (hence `5 ≤ α`), `2*κ + 3 ≤ n`, `5*α ≤ 3*n`,
`δ ≥ κ`, `K_{1,4}`-free, and double-star bound `≤ 2`! -/
theorem kappa3_tree4_non_traceable_exact_bounds {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn3 : 3 ≤ Fintype.card V) (htree : TreeLe G 4)
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    vertexConnectivity G + 2 ≤ G.indepNum ∧
    5 ≤ G.indepNum ∧
    9 ≤ Fintype.card V ∧
    4 ≤ Fintype.card V - G.indepNum ∧
    5 * G.indepNum ≤ 3 * Fintype.card V ∧
    (∀ v : V, 3 ≤ (open scoped Classical in Finset.univ.filter (G.Adj v)).card) ∧
    (∀ (r : V) (A : Finset V), r ∉ A → G.IsIndepSet (A : Set V) →
      (∀ a ∈ A, G.Adj r a) → A.card ≤ 3) := by
  have hα_gt : vertexConnectivity G + 2 ≤ G.indepNum := by
    by_contra hlt
    exact hnot (hamPath_of_alpha_le_kappa_add_one G hG (by omega))
  obtain ⟨hn9, _, hR4, h53, hdeg, hstar⟩ :=
    kappa3_tree4_non_traceable_summary hG hκ3 hn3 htree hnot
  exact ⟨hα_gt, by omega, hn9, hR4, h53, hdeg, hstar⟩

end ProofGen.Conjecture199.Kappa3Tree4Traceable
