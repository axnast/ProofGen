import ProofGen.Conjecture199.Conjecture199Kappa3Tree5TwoComp

/-!
# WOWII Conjecture 199 — A.2: `4`-Connected `TreeLe G 5` Quantitative Closure (Module #297)

Unconditional quantitative bounds pushing ANY `4`-connected counterexample to
A.2 (`κ ≥ 4, TreeLe G 5`) from `|V| ≥ 9` up to **`|V| ≥ 12, α ≥ 6, |V| - α ≥ 6`**:

1. **`hamPath_of_alpha_le_five_kappa_ge_four`**:
   Every `4`-connected graph with `G.indepNum ≤ 5` is unconditionally traceable
   (direct Chvátal–Erdős!).
2. **`deg_ge_four_of_kappa_ge_four`**:
   Every vertex in a `4`-connected graph (`|V| ≥ 5`) has degree at least `4`.
3. **`indep_le_compl_of_kappa4_tree5`**:
   Double-counting bound: for any `4`-connected graph (`|V| ≥ 5`) with
   `TreeLe G 5` and any independent set `I`,
     **`I.card ≤ (Finset.univ \ I).card`** (i.e., **`2 * I.card ≤ |V|`**)!
4. **`non_traceable_kappa4_tree5_bounds`**:
   Every non-traceable `4`-connected graph (`|V| ≥ 5`) with `TreeLe G 5` satisfies:
   **`12 ≤ Fintype.card V`**, **`6 ≤ G.indepNum`**,
   **`6 ≤ Fintype.card V - G.indepNum`**, and **`2 * G.indepNum ≤ Fintype.card V`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5FourConn

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa3Tree5Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every `4`-connected graph with `G.indepNum ≤ 5` has a Hamiltonian path
(direct Chvátal–Erdős corollary). -/
theorem hamPath_of_alpha_le_five_kappa_ge_four {G : SimpleGraph V}
    (hG : G.Connected) (hκ4 : 4 ≤ vertexConnectivity G)
    (hα5 : G.indepNum ≤ 5) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian :=
  hamPath_of_alpha_le_kappa_add_one G hG (by omega)

/-- Every vertex in a `4`-connected graph (`|V| ≥ 5`) has degree at least `4`. -/
theorem deg_ge_four_of_kappa_ge_four {G : SimpleGraph V}
    (hG : G.Connected) (hκ4 : 4 ≤ vertexConnectivity G)
    (hn5 : 5 ≤ Fintype.card V) (v : V) :
    4 ≤ (open scoped Classical in Finset.univ.filter (G.Adj v)).card := by
  classical
  by_contra hlt
  have hle3 : (Finset.univ.filter (G.Adj v)).card ≤ 3 := by omega
  let S := Finset.univ.filter (G.Adj v)
  have hSle3 : S.card ≤ 3 := hle3
  have hv_not : v ∉ S := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hnc : ¬ (G.induce (S : Set V)ᶜ).Connected := by
    intro hconn
    have hcard : (insert v S).card ≤ 4 := by
      rw [Finset.card_insert_of_notMem hv_not]; omega
    have hlt' : (insert v S).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
    have hwv : w ≠ v := fun h => hw (by simp [h])
    have hwS : w ∉ S := fun h => hw (by simp [h])
    obtain ⟨p⟩ := hconn.preconnected ⟨v, hv_not⟩ ⟨w, hwS⟩
    cases p with
    | nil => exact hwv rfl
    | @cons _ u _ hvu _ => exact u.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩)
  have hκ_le : vertexConnectivity G ≤ S.card := by
    unfold vertexConnectivity
    rw [ite_eq_left hG]
    exact Nat.sInf_le ⟨S, rfl, Or.inl hnc⟩
  omega

/-- **Double-counting bound for `4`-connected `TreeLe G 5` (Module #297):**
For any independent set `I`, **`I.card ≤ (Finset.univ \ I).card`**. -/
theorem indep_le_compl_of_kappa4_tree5 {G : SimpleGraph V}
    (hG : G.Connected) (hκ4 : 4 ≤ vertexConnectivity G)
    (hn5 : 5 ≤ Fintype.card V) (htree : TreeLe G 5)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    I.card ≤ (Finset.univ \ I).card := by
  classical
  let R := Finset.univ \ I
  have hlow : ∀ v ∈ I, 4 ≤ (R.filter (G.Adj v)).card := fun v hv => by
    have hsub : Finset.univ.filter (G.Adj v) ⊆ R.filter (G.Adj v) := fun u hu => by
      have hvu := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huI => ?_⟩, hvu⟩
      exact hI hv huI (G.ne_of_adj hvu) hvu
    exact (deg_ge_four_of_kappa_ge_four hG hκ4 hn5 v).trans (Finset.card_le_card hsub)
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
  have hL : 4 * I.card ≤ ∑ v ∈ I, (R.filter (G.Adj v)).card := by
    calc 4 * I.card = ∑ _v ∈ I, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ I, (R.filter (G.Adj v)).card := Finset.sum_le_sum hlow
  have hU : ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ 4 * R.card := by
    calc ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ ∑ _r ∈ R, 4 := Finset.sum_le_sum hhigh
      _ = 4 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  change I.card ≤ R.card
  omega

/-- **Quantitative bounds for every non-traceable `4`-connected `TreeLe G 5` graph (Module #297):**
`12 ≤ |V|`, `6 ≤ α(G)`, `6 ≤ |V| - α(G)`, and `2 * α(G) ≤ |V|`. -/
theorem non_traceable_kappa4_tree5_bounds {G : SimpleGraph V}
    (hG : G.Connected) (hκ4 : 4 ≤ vertexConnectivity G)
    (hn5 : 5 ≤ Fintype.card V) (htree : TreeLe G 5)
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    12 ≤ Fintype.card V ∧
    6 ≤ G.indepNum ∧
    6 ≤ Fintype.card V - G.indepNum ∧
    2 * G.indepNum ≤ Fintype.card V := by
  have hα6 : 6 ≤ G.indepNum := by
    by_contra hlt
    exact hnot (hamPath_of_alpha_le_five_kappa_ge_four hG hκ4 (by omega))
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hR : (Finset.univ \ I).card = Fintype.card V - G.indepNum := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hI.card_eq]
  have hle := indep_le_compl_of_kappa4_tree5 hG hκ4 hn5 htree hI.isIndepSet
  rw [hI.card_eq, hR] at hle
  omega

end ProofGen.Conjecture199.Kappa3Tree5FourConn
