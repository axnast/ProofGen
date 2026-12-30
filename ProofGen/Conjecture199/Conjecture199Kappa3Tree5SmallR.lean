import ProofGen.Conjecture199.Conjecture199Kappa3Tree5Core
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeKappa2
import ProofGen.Conjecture199.Conjecture199ChvatalErdos

/-!
# WOWII Conjecture 199 — A.2: `κ = 3, tree(G) ≤ 5` Quantitative `α` / `|R|` Reduction (Module #280)

Unconditional quantitative bounds for `κ ≥ 3, TreeLe G 5`:

1. **`hamPath_of_alpha_le_four_kappa_ge_three`**:
   Every `3`-connected graph with `G.indepNum ≤ 4` is traceable (Chvátal–Erdős!).
2. **`three_mul_indep_le_four_mul_compl_of_tree_le_5`**:
   Double-counting bound: for any `3`-connected graph (`|V| ≥ 4`) with
   `TreeLe G 5` and any independent set `I`,
     **`3 * I.card ≤ 4 * (Finset.univ \ I).card`**
   (equivalently **`7 * I.card ≤ 4 * Fintype.card V`**!).
3. **`non_traceable_kappa3_tree5_bounds`**:
   Every non-traceable `3`-connected graph (`|V| ≥ 4`) with `TreeLe G 5` satisfies:
   **`5 ≤ G.indepNum`**, **`4 ≤ Fintype.card V - G.indepNum`**,
   **`9 ≤ Fintype.card V`**, and **`7 * G.indepNum ≤ 4 * Fintype.card V`**!
4. **`indep_le_five_of_compl_eq_four_tree_le_5`**:
   When `|V \ I| = 4`, `I.card ≤ 5` automatically.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5SmallR

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa3Tree5Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every `3`-connected graph with `G.indepNum ≤ 4` has a Hamiltonian path
(direct Chvátal–Erdős corollary). -/
theorem hamPath_of_alpha_le_four_kappa_ge_three {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hα4 : G.indepNum ≤ 4) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian :=
  hamPath_of_alpha_le_kappa_add_one G hG (by omega)

/-- Every vertex in a `3`-connected graph (`|V| ≥ 4`) has degree at least `3`. -/
theorem deg_ge_three_of_kappa_ge_three {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn4 : 4 ≤ Fintype.card V) (v : V) :
    3 ≤ (open scoped Classical in Finset.univ.filter (G.Adj v)).card := by
  classical
  by_contra hlt
  have hle2 : (Finset.univ.filter (G.Adj v)).card ≤ 2 := by omega
  let S := Finset.univ.filter (G.Adj v)
  have hSle2 : S.card ≤ 2 := hle2
  have hv_not : v ∉ S := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hnc : ¬ (G.induce (S : Set V)ᶜ).Connected := by
    intro hconn
    have hex : ∃ w : V, w ≠ v ∧ w ∉ S := by
      have hcard : (insert v S).card ≤ 3 := by
        rw [Finset.card_insert_of_notMem hv_not]; omega
      have hlt' : (insert v S).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
      exact ⟨w, fun h => hw (by simp [h]), fun h => hw (by simp [h])⟩
    obtain ⟨w, hwv, hwS⟩ := hex
    obtain ⟨p⟩ := hconn.preconnected ⟨v, hv_not⟩ ⟨w, hwS⟩
    cases p with
    | nil => exact hwv rfl
    | @cons _ u _ hvu _ => exact u.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩)
  have hκ_le : vertexConnectivity G ≤ S.card := by
    unfold vertexConnectivity
    rw [ite_eq_left hG]
    exact Nat.sInf_le ⟨S, rfl, Or.inl hnc⟩
  omega

/-- **Double-counting bound for `κ ≥ 3, tree(G) ≤ 5` (Module #280):**
For any independent set `I`, **`3 * I.card ≤ 4 * (Finset.univ \ I).card`**. -/
theorem three_mul_indep_le_four_mul_compl_of_tree_le_5 {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn4 : 4 ≤ Fintype.card V) (htree : TreeLe G 5)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    3 * I.card ≤ 4 * (Finset.univ \ I).card := by
  classical
  let R := Finset.univ \ I
  have hlow : ∀ v ∈ I, 3 ≤ (R.filter (G.Adj v)).card := fun v hv => by
    have hsub : Finset.univ.filter (G.Adj v) ⊆ R.filter (G.Adj v) := fun u hu => by
      have hvu := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huI => ?_⟩, hvu⟩
      exact hI hv huI (G.ne_of_adj hvu) hvu
    exact (deg_ge_three_of_kappa_ge_three hG hκ3 hn4 v).trans (Finset.card_le_card hsub)
  have hhigh : ∀ r ∈ R, (I.filter (G.Adj r)).card ≤ 4 := fun r hr => by
    have hr_not : r ∉ I.filter (G.Adj r) := fun h =>
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mp h).1
    have hind' : G.IsIndepSet ((I.filter (G.Adj r)) : Set V) :=
      hI.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
    exact indep_nbrs_le_four_of_tree_le_5 htree hr_not
      (fun x hx => (Finset.mem_filter.mp hx).2) hind'
  have hsum_eq : ∑ v ∈ I, (R.filter (G.Adj v)).card = ∑ r ∈ R, (I.filter (G.Adj r)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj v r
    · simp [h, h.symm]
    · simp [h, show ¬ G.Adj r v from fun h' => h h'.symm]
  have hL : 3 * I.card ≤ ∑ v ∈ I, (R.filter (G.Adj v)).card := by
    calc 3 * I.card = ∑ _v ∈ I, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ I, (R.filter (G.Adj v)).card := Finset.sum_le_sum hlow
  have hU : ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ 4 * R.card := by
    calc ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ ∑ _r ∈ R, 4 := Finset.sum_le_sum hhigh
      _ = 4 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  change 3 * I.card ≤ 4 * R.card
  omega

/-- When `|V \ I| = 4` under `κ ≥ 3, TreeLe G 5`, automatically `|I| ≤ 5`. -/
theorem indep_le_five_of_compl_eq_four_tree_le_5 {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn4 : 4 ≤ Fintype.card V) (htree : TreeLe G 5)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hR4 : (Finset.univ \ I).card = 4) :
    I.card ≤ 5 := by
  have h := three_mul_indep_le_four_mul_compl_of_tree_le_5 hG hκ3 hn4 htree hI
  omega

/-- **Quantitative bounds for every non-traceable `3`-connected `TreeLe G 5` graph (Module #280):**
`9 ≤ |V|`, `5 ≤ α(G)`, `4 ≤ |V| - α(G)`, and `7 * α(G) ≤ 4 * |V|`. -/
theorem non_traceable_kappa3_tree5_bounds {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn4 : 4 ≤ Fintype.card V) (htree : TreeLe G 5)
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    9 ≤ Fintype.card V ∧
    5 ≤ G.indepNum ∧
    4 ≤ Fintype.card V - G.indepNum ∧
    7 * G.indepNum ≤ 4 * Fintype.card V := by
  have hα5 : 5 ≤ G.indepNum := by
    by_contra hlt
    exact hnot (hamPath_of_alpha_le_four_kappa_ge_three hG hκ3 (by omega))
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hR : (Finset.univ \ I).card = Fintype.card V - G.indepNum := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hI.card_eq]
  have h34 := three_mul_indep_le_four_mul_compl_of_tree_le_5 hG hκ3 hn4 htree hI.isIndepSet
  rw [hI.card_eq, hR] at h34
  omega

end ProofGen.Conjecture199.Kappa3Tree5SmallR
