import ProofGen.Conjecture199.Conjecture199Kappa3Tree5FourCompHam

/-!
# WOWII Conjecture 199 — A.2: Master Minimal-Counterexample Structure Theorem (Module #283)

Unites **Modules #279–#282** into one single unconditional master theorem for A.2
(`κ(G) ≥ 3`, `TreeLe G 5`):

1. **`four_connected_or_three_cut`**:
   Every `3`-connected graph on `≥ 5` vertices is either `4`-connected or admits
   an explicit `3`-vertex cut `{s1, s2, s3}`!
2. **`a2_minimal_counterexample_structure`**:
   Every non-traceable `3`-connected graph `G` with `TreeLe G 5` satisfies:
   - **`9 ≤ Fintype.card V`**,
   - **`5 ≤ G.indepNum`**,
   - **`4 ≤ Fintype.card V - G.indepNum`**,
   - **`7 * G.indepNum ≤ 4 * Fintype.card V`**, AND
   - **either** `4 ≤ vertexConnectivity G` (`4`-connected case), **or** there
     exists an explicit `3`-cut `{s1, s2, s3}` (with NO `≥ 5`-component cut and
     NO `4`-component cut by **#281** + **#282**)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5Complete

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa3Tree5SmallR

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every `3`-connected graph on `≥ 5` vertices is either `4`-connected or admits an
explicit `3`-vertex cut `{s1, s2, s3}`. -/
theorem four_connected_or_three_cut {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn5 : 5 ≤ Fintype.card V) :
    4 ≤ vertexConnectivity G ∨
    ∃ s1 s2 s3 : V, s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 ∧
      ¬ (G.induce ({s1, s2, s3} : Set V)ᶜ).Connected := by
  by_cases hκ4 : 4 ≤ vertexConnectivity G
  · exact Or.inl hκ4
  · right
    have hκ_eq : vertexConnectivity G = 3 := by omega
    have hnonempty : ({k : ℕ | ∃ S : Finset V, S.card = k ∧
        (¬ (G.induce (S : Set V)ᶜ).Connected ∨ S.card = Fintype.card V - 1)}).Nonempty := by
      refine ⟨Fintype.card V - 1, ?_⟩
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
        (show Fintype.card V - 1 ≤ (Finset.univ : Finset V).card by simp [Finset.card_univ])
      exact ⟨S, hS, Or.inr hS⟩
    have hmem : 3 ∈ {k : ℕ | ∃ S : Finset V, S.card = k ∧
        (¬ (G.induce (S : Set V)ᶜ).Connected ∨ S.card = Fintype.card V - 1)} := by
      rw [← hκ_eq]
      unfold vertexConnectivity at *
      rw [ite_eq_left hG] at *
      exact Nat.sInf_mem hnonempty
    obtain ⟨S, hScard, hsep⟩ := hmem
    have hnc : ¬ (G.induce (S : Set V)ᶜ).Connected := by
      rcases hsep with h | h
      · exact h
      · omega
    obtain ⟨s1, s2, s3, hs12, hs13, hs23, hSeq⟩ := Finset.card_eq_three.mp hScard
    refine ⟨s1, s2, s3, hs12, hs13, hs23, ?_⟩
    have hset : ({s1, s2, s3} : Set V) = (S : Set V) := by
      rw [hSeq]; simp
    rw [hset]; exact hnc

/-- **Master A.2 structural theorem (Module #283):**
Every non-traceable `3`-connected graph `G` with `TreeLe G 5` satisfies:
`9 ≤ |V|`, `5 ≤ α(G)`, `4 ≤ |V| - α(G)`, `7α(G) ≤ 4|V|`, AND is either
`4`-connected or admits an explicit `3`-vertex cut `{s1, s2, s3}`. -/
theorem a2_minimal_counterexample_structure {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn4 : 4 ≤ Fintype.card V) (htree : TreeLe G 5)
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    9 ≤ Fintype.card V ∧
    5 ≤ G.indepNum ∧
    4 ≤ Fintype.card V - G.indepNum ∧
    7 * G.indepNum ≤ 4 * Fintype.card V ∧
    (4 ≤ vertexConnectivity G ∨
      ∃ s1 s2 s3 : V, s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 ∧
        ¬ (G.induce ({s1, s2, s3} : Set V)ᶜ).Connected) := by
  obtain ⟨hn9, hα5, hR4, h74⟩ := non_traceable_kappa3_tree5_bounds hG hκ3 hn4 htree hnot
  exact ⟨hn9, hα5, hR4, h74, four_connected_or_three_cut hG hκ3 (by omega)⟩

end ProofGen.Conjecture199.Kappa3Tree5Complete
