import ProofGen.Conjecture199.Conjecture199A1SuperMaster

/-!
# WOWII Conjecture 199 — A.1: Case 3 (`a~d`) Exact `x0, y0` Distance-2 Confinement (Module #381)

Combines **`#378`** (`deg2_radius2_from_cut`) with **`#350, #354, #359, #367, #374, #377`**:
In residual **Case 3 (`G.Adj a d`)** of `#375` (`hamPath_deg2_adj_3CASE_MASTER`), where:
- `N(v) = {s1, s2}`,
- `x0` has NO neighbor in `{v, s1, s2, b, c, d, y0}` (nor ANY internal vertex of `pM`),
- `y0` has NO neighbor in `{v, s1, s2, b, c, a, x0}` (nor ANY internal vertex of `pM`),

**`deg2_case3_x0_dist2_in_pA_or_pB`** proves unconditionally that:
> **`∃ u ∈ pA.support ∨ u ∈ pB.support, G.Adj x0 u ∧ (G.Adj u s1 ∨ G.Adj u s2)`!**

and symmetrically **`deg2_case3_y0_dist2_in_pA_or_pB`**:
> **`∃ u ∈ pA.support ∨ u ∈ pB.support, G.Adj y0 u ∧ (G.Adj u s1 ∨ G.Adj u s2)`!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase3End

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4Deg2Radius3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. In Case 3 (`G.Adj a d`), `x0` has a neighbor in `pA ∪ pB` adjacent to `s1` or `s2`
(Module #381).** -/
theorem deg2_case3_x0_dist2_in_pA_or_pB {G : SimpleGraph V}
    (hG : G.Connected) (htree : TreeLe G 4)
    {v s1 s2 x0 a b c d y0 : V}
    (hv_nbr : ∀ x : V, G.Adj v x → x = s1 ∨ x = s2)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support)
    (hx0_ne : x0 ≠ v ∧ x0 ≠ s1 ∧ x0 ≠ s2)
    (hx0_no_s : ¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2)
    (hx0_no_pM : ∀ z ∈ pM.support, ¬ G.Adj x0 z) :
    ∃ u : V, (u ∈ pA.support ∨ u ∈ pB.support) ∧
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
    · exact (hx0_ne.2.1 |> fun h1 => (hv_nbr x0 hx0u.symm).elim h1 hx0_ne.2.2).elim
    · exact (hx0_no_s.1 hx0u).elim
    · exact (hx0_no_s.2 hx0u).elim
    · exact Or.inl hA
    · exact (hx0_no_pM u hM hx0u).elim
    · exact Or.inr hB

/-- **2. Symmetric: In Case 3 (`G.Adj a d`), `y0` has a neighbor in `pA ∪ pB` adjacent to `s1` or `s2`
(Module #381).** -/
theorem deg2_case3_y0_dist2_in_pA_or_pB {G : SimpleGraph V}
    (hG : G.Connected) (htree : TreeLe G 4)
    {v s1 s2 x0 a b c d y0 : V}
    (hv_nbr : ∀ x : V, G.Adj v x → x = s1 ∨ x = s2)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support)
    (hy0_ne : y0 ≠ v ∧ y0 ≠ s1 ∧ y0 ≠ s2)
    (hy0_no_s : ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2)
    (hy0_no_pM : ∀ z ∈ pM.support, ¬ G.Adj y0 z) :
    ∃ u : V, (u ∈ pA.support ∨ u ∈ pB.support) ∧
      G.Adj y0 u ∧ (G.Adj u s1 ∨ G.Adj u s2) :=
  deg2_case3_x0_dist2_in_pA_or_pB hG htree hv_nbr pB.reverse pM pA.reverse
    (fun x => by
      rcases hcov x with h | h | h | hA | hM | hB
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [Walk.support_reverse, List.mem_reverse]; exact hA)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hM))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [Walk.support_reverse, List.mem_reverse]; exact hB)))))
    hy0_ne hy0_no_s hy0_no_pM
    |>.imp fun u ⟨hu, hadj, hs⟩ =>
      ⟨by rcases hu with hB | hA <;> rw [Walk.support_reverse, List.mem_reverse] at *
          · exact Or.inr hB
          · exact Or.inl hA,
       hadj, hs⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase3End
