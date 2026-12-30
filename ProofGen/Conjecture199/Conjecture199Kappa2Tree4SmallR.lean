import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Core
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeKappa2
import ProofGen.Conjecture199.Conjecture199ChvatalErdos

/-!
# WOWII Conjecture 199 — A.1: `κ = 2, tree(G) ≤ 4` Quantitative `α` / `|R|` Reduction (Module #256)

Combines **Module #132** (`deg_ge_two_of_kappa_ge_two`), **Module #253**
(`indep_nbrs_le_three_of_tree_le_4`), and **Chvátal–Erdős**
(`hamPath_of_alpha_le_kappa_add_one`) into exact unconditional bounds for A.1
(`κ(G) ≥ 2`, `TreeLe G 4`, zero `sorry`, zero custom axioms):

1. **`hamPath_of_alpha_le_three_kappa_ge_two`**:
   Every `2`-connected graph with `G.indepNum ≤ 3` has a Hamiltonian path.
2. **`two_mul_indep_le_three_mul_compl_of_tree_le_4`**:
   Double-counting bound: for any `2`-connected graph `G` (`|V| ≥ 3`) with
   `TreeLe G 4` and any independent set `I`,
     `2 * I.card ≤ 3 * (Finset.univ \ I).card`
   (equivalently `5 * I.card ≤ 3 * Fintype.card V`!).
3. **`non_traceable_kappa2_tree4_bounds`**:
   Every non-traceable `2`-connected graph `G` (`|V| ≥ 3`) with `TreeLe G 4`
   satisfies **`4 ≤ G.indepNum`**, **`7 ≤ Fintype.card V`**, and
   **`5 * G.indepNum ≤ 3 * Fintype.card V`**!
4. **`indep_le_four_of_compl_eq_three_tree_le_4`**:
   When `|V \ I| = 3`, `I.card ≤ 4` automatically.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4SmallR

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.BJLemmaVConeKappa2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every `2`-connected graph with `G.indepNum ≤ 3` has a Hamiltonian path
(direct Chvátal–Erdős corollary). -/
theorem hamPath_of_alpha_le_three_kappa_ge_two {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hα3 : G.indepNum ≤ 3) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian :=
  hamPath_of_alpha_le_kappa_add_one G hG (by omega)

/-- **Double-counting bound for `κ ≥ 2, tree(G) ≤ 4` (Module #256):**
For any independent set `I`, `2 * I.card ≤ 3 * (Finset.univ \ I).card`
(since every `v ∈ I` has `≥ 2` neighbors in `R = V \ I`, and every `r ∈ R`
has `≤ 3` neighbors in `I` by `K_{1,4}`-freeness). -/
theorem two_mul_indep_le_three_mul_compl_of_tree_le_4 {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    2 * I.card ≤ 3 * (Finset.univ \ I).card := by
  classical
  let R : Finset V := Finset.univ \ I
  have hlo : 2 * I.card ≤ ∑ v ∈ I, (R.filter (G.Adj v)).card := by
    calc 2 * I.card = ∑ _ ∈ I, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ I, (R.filter (G.Adj v)).card := by
        apply Finset.sum_le_sum; intro v hv
        obtain ⟨S, hScard, hS⟩ := deg_ge_two_of_kappa_ge_two hG hκ2 hcard3 v
        have hsub : S ⊆ R.filter (G.Adj v) := fun y hy => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ?_⟩, hS y hy⟩
          intro hyI
          exact hI hv hyI (G.ne_of_adj (hS y hy)) (hS y hy)
        exact hScard.trans (Finset.card_le_card hsub)
  have hswap : ∑ v ∈ I, (R.filter (G.Adj v)).card = ∑ r ∈ R, (I.filter (G.Adj r)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj v r
    · simp [h, h.symm]
    · simp [h, show ¬ G.Adj r v from fun hr => h hr.symm]
  have hhi : ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ 3 * R.card := by
    calc ∑ r ∈ R, (I.filter (G.Adj r)).card
        ≤ ∑ _ ∈ R, 3 := Finset.sum_le_sum fun r hr => by
          have hr_notI : r ∉ I := (Finset.mem_sdiff.mp hr).2
          have hsub_indep : G.IsIndepSet ((I.filter (G.Adj r) : Finset V) : Set V) :=
            hI.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
          have hr_not : r ∉ I.filter (G.Adj r) := fun hm => hr_notI (Finset.mem_filter.mp hm).1
          exact indep_nbrs_le_three_of_tree_le_4 htree hr_not hsub_indep
            (fun a ha => (Finset.mem_filter.mp ha).2)
      _ = 3 * R.card := by simp [Nat.mul_comm]
  exact hlo.trans (hswap ▸ hhi)

/-- Immediate corollary: if `|V \ I| = 3`, then `I.card ≤ 4`. -/
theorem indep_le_four_of_compl_eq_three_tree_le_4 {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hR3 : (Finset.univ \ I).card = 3) :
    I.card ≤ 4 := by
  have := two_mul_indep_le_three_mul_compl_of_tree_le_4 hG hκ2 hcard3 htree hI
  omega

/-- **Master quantitative reduction for A.1 (`κ ≥ 2, tree(G) ≤ 4`) (Module #256):**
Every non-traceable `2`-connected graph with `TreeLe G 4` satisfies
`4 ≤ G.indepNum`, `7 ≤ Fintype.card V`, and `5 * G.indepNum ≤ 3 * Fintype.card V`. -/
theorem non_traceable_kappa2_tree4_bounds {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (htree : TreeLe G 4)
    (hnt : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    4 ≤ G.indepNum ∧ 7 ≤ Fintype.card V ∧ 5 * G.indepNum ≤ 3 * Fintype.card V := by
  classical
  have hα4 : 4 ≤ G.indepNum := by
    by_contra hlt
    exact hnt (hamPath_of_alpha_le_three_kappa_ge_two hG hκ2 (by omega))
  obtain ⟨I, hI_indep⟩ := G.exists_isNIndepSet_indepNum
  have hI_set : G.IsIndepSet (I : Set V) := hI_indep.1
  have hI_eq : I.card = G.indepNum := hI_indep.2
  have hbound := two_mul_indep_le_three_mul_compl_of_tree_le_4 hG hκ2 hcard3 htree hI_set
  have hcompl : (Finset.univ \ I).card = Fintype.card V - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
  have hle : I.card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ I)
  omega

end ProofGen.Conjecture199.Kappa2Tree4SmallR
