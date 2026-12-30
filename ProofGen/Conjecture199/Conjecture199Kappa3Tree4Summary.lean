import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjCase3End

/-!
# WOWII Conjecture 199 — A.1: Unified `κ ≥ 3` Non-Traceable Profile & Case 5 Distance-2 Law (Module #382)

1. **`kappa3_tree4_non_traceable_full_profile`**:
   Combines **`#352, #357, #369, #370, #378`** into a single theorem: any hypothetical
   non-traceable `3`-connected `TreeLe G 4` graph simultaneously satisfies:
   - `5 ≤ G.indepNum`,
   - `2 * G.indepNum + 1 ≤ Fintype.card V`,
   - `11 ≤ Fintype.card V`,
   - `vertexConnectivity G * G.indepNum ≤ 3 * (Fintype.card V - G.indepNum)`,
   - `∀ x y : V, ∃ p : G.Walk x y, p.length ≤ 3` (diameter `≤ 3`).
2. **`deg2_case5_x0_dist2_in_C2`**:
   In residual **Case 5 (`G.Adj a b ∧ G.Adj c d`)** of `#375`, where `x0` has no edge
   to `{s1, s2}`, `x0` has a neighbor `u ∈ pA ∪ pM ∪ pB` adjacent to `s1` or `s2`.

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4Summary

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa3Tree4DoubleCount
open ProofGen.Conjecture199.Kappa3Tree4ElevenVertices
open ProofGen.Conjecture199.Kappa2Tree4Deg2Radius3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. Unified structural profile of any hypothetical non-traceable
`3`-connected `TreeLe G 4` graph (Module #382).** -/
theorem kappa3_tree4_non_traceable_full_profile {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn3 : 3 ≤ Fintype.card V) (htree : TreeLe G 4)
    (hnt : ¬ ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian) :
    5 ≤ G.indepNum ∧
    2 * G.indepNum + 1 ≤ Fintype.card V ∧
    11 ≤ Fintype.card V ∧
    vertexConnectivity G * G.indepNum ≤ 3 * (Fintype.card V - G.indepNum) ∧
    (∀ x y : V, ∃ p : G.Walk x y, p.length ≤ 3) := by
  obtain ⟨hα5, h2α, h11⟩ := kappa3_tree4_non_traceable_eleven_vertices hG hκ3 hn3 htree hnt
  have hdc := kappa_tree4_indep_double_count hG (by omega) htree
  exact ⟨hα5, h2α, h11, hdc, tree4_diam_le_three hG htree⟩

/-- **2. In Case 5 (`G.Adj a b ∧ G.Adj c d`), `x0` has a neighbor in `pA ∪ pM ∪ pB`
adjacent to `s1` or `s2` (Module #382).** -/
theorem deg2_case5_x0_dist2_in_C2 {G : SimpleGraph V}
    (hG : G.Connected) (htree : TreeLe G 4)
    {v s1 s2 x0 a b c d y0 : V}
    (hv_nbr : ∀ x : V, G.Adj v x → x = s1 ∨ x = s2)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support)
    (hx0_ne : x0 ≠ v ∧ x0 ≠ s1 ∧ x0 ≠ s2)
    (hx0_no_s : ¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2) :
    ∃ u : V, (u ∈ pA.support ∨ u ∈ pM.support ∨ u ∈ pB.support) ∧
      G.Adj x0 u ∧ (G.Adj u s1 ∨ G.Adj u s2) := by
  rcases deg2_radius2_from_cut hG htree hv_nbr x0 with
    h | h | h | h | h | ⟨u, hx0u, hu_s⟩
  · exact (hx0_ne.1 h).elim
  · exact (hx0_ne.2.1 h).elim
  · exact (hx0_ne.2.2 h).elim
  · exact (hx0_no_s.1 h).elim
  · exact (hx0_no_s.2 h).elim
  · refine ⟨u, ?_, hx0u, hu_s⟩
    rcases hcov u with rfl | rfl | rfl | hA | hM | hB
    · exact ((hv_nbr x0 hx0u.symm).elim hx0_ne.2.1 hx0_ne.2.2).elim
    · exact (hx0_no_s.1 hx0u).elim
    · exact (hx0_no_s.2 hx0u).elim
    · exact Or.inl hA
    · exact Or.inr (Or.inl hM)
    · exact Or.inr (Or.inr hB)

end ProofGen.Conjecture199.Kappa3Tree4Summary
