import ProofGen.Conjecture199.Conjecture199Kappa3Tree4Summary

/-!
# WOWII Conjecture 199 — A.1: Complete Case 4 & Case 5 Endpoint Dichotomies (Module #383)

Completes the endpoint-confinement suite across **all three** residual cases of `#375`:
- **Case 3 (`a~d`)**: `#381` (`deg2_case3_x0_dist2_in_pA_or_pB`, `deg2_case3_y0_dist2_in_pA_or_pB`),
- **Case 4 (`s2~b ∧ s1~c`)**: below (`deg2_case4_x0_dichotomy`, `deg2_case4_y0_dichotomy`),
- **Case 5 (`a~b ∧ c~d`)**: `#382` (`deg2_case5_x0_dist2_in_C2`) + below (`deg2_case5_y0_dist2_in_C2`).

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase4End

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2Radius3
open ProofGen.Conjecture199.Kappa3Tree4Summary

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. Symmetric Case 5 endpoint law for `y0` (Module #383).** -/
theorem deg2_case5_y0_dist2_in_C2 {G : SimpleGraph V}
    (hG : G.Connected) (htree : TreeLe G 4)
    {v s1 s2 x0 a b c d y0 : V}
    (hv_nbr : ∀ x : V, G.Adj v x → x = s1 ∨ x = s2)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support)
    (hy0_ne : y0 ≠ v ∧ y0 ≠ s1 ∧ y0 ≠ s2)
    (hy0_no_s : ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2) :
    ∃ u : V, (u ∈ pA.support ∨ u ∈ pM.support ∨ u ∈ pB.support) ∧
      G.Adj y0 u ∧ (G.Adj u s1 ∨ G.Adj u s2) := by
  rcases deg2_radius2_from_cut hG htree hv_nbr y0 with
    h | h | h | h | h | ⟨u, hy0u, hu_s⟩
  · exact (hy0_ne.1 h).elim
  · exact (hy0_ne.2.1 h).elim
  · exact (hy0_ne.2.2 h).elim
  · exact (hy0_no_s.1 h).elim
  · exact (hy0_no_s.2 h).elim
  · refine ⟨u, ?_, hy0u, hu_s⟩
    rcases hcov u with rfl | rfl | rfl | hA | hM | hB
    · exact ((hv_nbr y0 hy0u.symm).elim hy0_ne.2.1 hy0_ne.2.2).elim
    · exact (hy0_no_s.1 hy0u).elim
    · exact (hy0_no_s.2 hy0u).elim
    · exact Or.inl hA
    · exact Or.inr (Or.inl hM)
    · exact Or.inr (Or.inr hB)

/-- **2. Case 4 (`s2~b ∧ s1~c`) endpoint dichotomy for `x0` (Module #383).** -/
theorem deg2_case4_x0_dichotomy {G : SimpleGraph V}
    (hG : G.Connected) (htree : TreeLe G 4)
    {v s1 s2 x0 a b c d y0 : V}
    (hv_nbr : ∀ x : V, G.Adj v x → x = s1 ∨ x = s2)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support)
    (hx0_ne : x0 ≠ v ∧ x0 ≠ s1 ∧ x0 ≠ s2)
    (hx0_no_s2 : ¬ G.Adj x0 s2)
    (hx0_s1_imp_a : G.Adj x0 s1 → G.Adj x0 a) :
    (G.Adj x0 s1 ∧ G.Adj x0 a) ∨
    (∃ u : V, (u ∈ pA.support ∨ u ∈ pM.support ∨ u ∈ pB.support) ∧
      G.Adj x0 u ∧ (G.Adj u s1 ∨ G.Adj u s2)) := by
  by_cases hx0s1 : G.Adj x0 s1
  · exact Or.inl ⟨hx0s1, hx0_s1_imp_a hx0s1⟩
  · exact Or.inr (deg2_case5_x0_dist2_in_C2 hG htree hv_nbr pA pM pB hcov hx0_ne ⟨hx0s1, hx0_no_s2⟩)

/-- **3. Symmetric Case 4 (`s2~b ∧ s1~c`) endpoint dichotomy for `y0` (Module #383).** -/
theorem deg2_case4_y0_dichotomy {G : SimpleGraph V}
    (hG : G.Connected) (htree : TreeLe G 4)
    {v s1 s2 x0 a b c d y0 : V}
    (hv_nbr : ∀ x : V, G.Adj v x → x = s1 ∨ x = s2)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support)
    (hy0_ne : y0 ≠ v ∧ y0 ≠ s1 ∧ y0 ≠ s2)
    (hy0_no_s1 : ¬ G.Adj y0 s1)
    (hy0_s2_imp_d : G.Adj y0 s2 → G.Adj y0 d) :
    (G.Adj y0 s2 ∧ G.Adj y0 d) ∨
    (∃ u : V, (u ∈ pA.support ∨ u ∈ pM.support ∨ u ∈ pB.support) ∧
      G.Adj y0 u ∧ (G.Adj u s1 ∨ G.Adj u s2)) := by
  by_cases hy0s2 : G.Adj y0 s2
  · exact Or.inl ⟨hy0s2, hy0_s2_imp_d hy0s2⟩
  · exact Or.inr (deg2_case5_y0_dist2_in_C2 hG htree hv_nbr pA pM pB hcov hy0_ne ⟨hy0_no_s1, hy0s2⟩)

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase4End
