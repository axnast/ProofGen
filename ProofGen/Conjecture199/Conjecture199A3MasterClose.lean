import ProofGen.Conjecture199.Conjecture199TWeakKMaster
import ProofGen.Conjecture199.Conjecture199GapEx1Master
import ProofGen.Conjecture199.Conjecture199KappaGe4TreeBound
import ProofGen.Conjecture199.Conjecture199KappaGenSepBound

/-!
# WOWII Conjecture 199 — A.3: Unified `(T-Weak-Ex1) κ ≥ 3` Master Facade (Module #315)

Single-import consolidation of all verified **A.3 (`(T-Weak-Ex1) κ ≥ 3`)** and
general-`κ` `TreeLe G (κ + 2)` results (**#287, #288, #298, #299**):

1. **`a3_tweakK_familyA_all_kappa`**: all `κ ≥ 3, t ≥ 2` Family A separators impossible.
2. **`a3_tweakK_t1_all_kappa`**: all `κ ≥ 1, t = 1` `X1` separators impossible.
3. **`a3_tweakK_t0_X2`**: re-export of `tweakK_t0_X2_killed`.
4. **`a3_tweakK_beta_eq_t`**: re-export of `tweakK_beta_eq_t_killed`.
5. **`a3_blocks_le_sep`**: re-export of `blocks_le_sep`.
6. **`a3_general_kappa_summary`**: for ANY non-traceable `κ`-connected graph
   (`κ ≥ 1`, `κ + 1 ≤ |V|`) with `TreeLe G (κ + 2)`:
   - `κ + 2 ≤ α(G)`,
   - `∀ v, κ ≤ deg(v)`,
   - `κ * α(G) ≤ (κ + 1) * (|V| - α(G))`,
   - `(2 * κ + 1) * α(G) ≤ (κ + 1) * |V|`,
   - every star of independent neighbors has size `≤ κ + 1`.
7. **`a3_tight_no_bottleneck`** & **`a3_tight_alt_ham_path`**: direct re-exports from **#288**.
8. **`a3_clique_spanning_path`** & **`a3_splice_two_paths`**: direct re-exports from **#299**.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.A3MasterClose

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.TWeakKMaster
open ProofGen.Conjecture199.GapEx1Master
open ProofGen.Conjecture199.KappaGe4TreeBound
open ProofGen.Conjecture199.KappaGenSepBound

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev a3_tweakK_familyA_all_kappa := @tweakK_familyA_all_kappa_killed
abbrev a3_tweakK_t1_all_kappa := @tweakK_t1_all_kappa_killed
abbrev a3_tweakK_t0_X2 := @tweakK_t0_X2_killed
abbrev a3_tweakK_beta_eq_t := @tweakK_beta_eq_t_killed
abbrev a3_blocks_le_sep := @blocks_le_sep
abbrev a3_tight_no_bottleneck := @tight_no_bottleneck_under_excess_le_one
abbrev a3_tight_alt_ham_path := @tight_extBip_alt_ham_path
abbrev a3_clique_spanning_path := @exists_clique_spanning_path
abbrev a3_splice_two_paths := @splice_two_paths_via_vertex

/-- **Consolidated general-`κ` summary for any non-traceable `κ`-connected
`TreeLe G (κ + 2)` graph (Module #315).** -/
theorem a3_general_kappa_summary {G : SimpleGraph V} {κ : ℕ}
    (hG : G.Connected) (hκ1 : 1 ≤ κ) (hκ : κ ≤ vertexConnectivity G)
    (hn : κ + 1 ≤ Fintype.card V) (htree : TreeLe G (κ + 2))
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    κ + 2 ≤ G.indepNum ∧
    κ * G.indepNum ≤ (κ + 1) * (Fintype.card V - G.indepNum) ∧
    (2 * κ + 1) * G.indepNum ≤ (κ + 1) * Fintype.card V ∧
    (∀ v : V, κ ≤ (open scoped Classical in Finset.univ.filter (G.Adj v)).card) ∧
    (∀ (r : V) (A : Finset V), r ∉ A → G.IsIndepSet (A : Set V) →
      (∀ a ∈ A, G.Adj r a) → A.card ≤ κ + 1) := by
  obtain ⟨hα, _, _, h2⟩ := non_traceable_kappa_tree_bounds hκ1 hG hκ hn htree hnot
  refine ⟨hα, ?_, h2,
    fun v => deg_ge_kappa_of_vertexConnectivity_ge hG hκ hn v,
    fun _ _ hrA hI hA => star_bound_of_tree_le_kappa_add_two htree hrA hI hA⟩
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hle := kappa_mul_indep_le_kappa_add_one_mul_compl hG hκ hn htree hI.isIndepSet
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hI.card_eq] at hle
  exact hle

end ProofGen.Conjecture199.A3MasterClose
