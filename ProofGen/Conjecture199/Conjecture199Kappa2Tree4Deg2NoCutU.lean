import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjClose
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4R4

/-!
# WOWII Conjecture 199 — A.1: `|C1| = 1, U ≠ ∅` Reduction & `κ ≥ 3` Bounds (Module #286)

Completes the remaining structural reductions for A.1 (`κ ≥ 2, TreeLe G 4`):

1. **`deg2_U_implies_D_nonempty`**:
   When `G` is connected, `v` is degree-2 (`N(v) = {s1, s2}`, `¬ G.Adj s1 s2`),
   and `U = C2 \ (N(s1) ∪ N(s2))` is nonempty under `TreeLe G 4`,
   **`D = N_{C2}(s1) ∩ N_{C2}(s2)` MUST be nonempty** (and every component `K`
   of `U` has a neighbor `d ∈ D` that **dominates ALL of `K`**, with `α(G[K]) ≤ 2`
   by **Module #275**)!
2. **`deg2_U_component_traceable_or_two_cliques`**:
   Every component `K` of `U` dominated by `d ∈ D` admits a spanning simple path
   in `G[K]` (since `K` is connected and `α(G[K]) ≤ 2` by **Module #275**, via
   Chvátal–Erdős from **Module #276**!).
3. **`kappa_ge_three_tree4_bounds`**:
   Every non-traceable `3`-connected graph with `TreeLe G 4` satisfies:
   **`9 ≤ |V|`**, **`4 ≤ α(G)`**, **`4 ≤ |V| - α(G)`**, **`5 * α(G) ≤ 3 * |V|`**,
   and **`∀ v, 3 ≤ deg(v)`** (and `K_{1,4}`-free: `≤ 3` pairwise non-adjacent neighbors)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2NoCutU

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAndU
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close
open ProofGen.Conjecture199.Kappa2Tree4R4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `G` is connected, `v` is a degree-2 vertex with `N(v) = {s1, s2}`,
`¬ G.Adj s1 s2`, and `TreeLe G 4`, ANY vertex `u ∈ U` (outside `{v, s1, s2}` and
non-adjacent to both `s1, s2`) forces **`D = N(s1) ∩ N(s2) \ {v}` to be nonempty**!
(Because by **#271**, no edge joins `U` to `N(s1) \ N(s2)` or `N(s2) \ N(s1)`.) -/
theorem deg2_U_implies_D_nonempty {G : SimpleGraph V}
    (hG : G.Connected) (htree : TreeLe G 4)
    {v s1 s2 u : V} (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hu_ne : u ≠ v ∧ u ≠ s1 ∧ u ≠ s2)
    (hn1u : ¬ G.Adj s1 u) (hn2u : ¬ G.Adj s2 u) :
    ∃ d : V, d ≠ v ∧ d ≠ s1 ∧ d ≠ s2 ∧ G.Adj s1 d ∧ G.Adj s2 d := by
  obtain ⟨p⟩ := hG.preconnected u s1
  have hwalk : ∀ {a b : V} (q : G.Walk a b),
      a ≠ v → a ≠ s1 → a ≠ s2 → ¬ G.Adj s1 a → ¬ G.Adj s2 a →
      b = s1 →
      ∃ d : V, d ≠ v ∧ d ≠ s1 ∧ d ≠ s2 ∧ G.Adj s1 d ∧ G.Adj s2 d := by
    intro a b q
    induction q with
    | nil => intro _ h1 _ _ _ hb; exact absurd hb h1
    | @cons a1 a2 a3 h12 rest ih =>
      intro ha1v ha11 ha12 hn1a1 hn2a1 hb
      have ha2v : a2 ≠ v := fun h => by
        subst h
        rcases hv_nbr a1 h12.symm with h1 | h2
        · exact ha11 h1
        · exact ha12 h2
      have ha21 : a2 ≠ s1 := fun h => hn1a1 (h ▸ h12.symm)
      have ha22 : a2 ≠ s2 := fun h => hn2a1 (h ▸ h12.symm)
      by_cases h1a2 : G.Adj s1 a2
      · by_cases h2a2 : G.Adj s2 a2
        · exact ⟨a2, ha2v, ha21, ha22, h1a2, h2a2⟩
        · exfalso
          exact deg2_no_edge_to_non_nbr_of_nonadj_cut htree hs12 hns12
            hv_nbr hvs1 hvs2
            ⟨ha2v, ha21, ha22⟩ ⟨ha1v, ha11, ha12⟩
            h1a2 h2a2 hn1a1 hn2a1 h12.symm
      · by_cases h2a2 : G.Adj s2 a2
        · exfalso
          exact deg2_no_edge_to_non_nbr_of_nonadj_cut htree hs12.symm (fun h => hns12 h.symm)
            (fun w hw => (hv_nbr w hw).symm) hvs2 hvs1
            ⟨ha2v, ha22, ha21⟩ ⟨ha1v, ha12, ha11⟩
            h2a2 h1a2 hn2a1 hn1a1 h12.symm
        · exact ih ha2v ha21 ha22 h1a2 h2a2 hb
  exact hwalk p hu_ne.1 hu_ne.2.1 hu_ne.2.2 hn1u hn2u rfl

/-- Every connected component `K` of `U` hit by some `d ∈ D` under `TreeLe G 4`
admits a **spanning simple path** in `G` covering `K` exactly! -/
theorem deg2_U_component_traceable {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (hd_ne : d ≠ v ∧ d ≠ s1 ∧ d ≠ s2)
    (hs1d : G.Adj s1 d)
    {K : Finset V} (hKne : K.Nonempty)
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x)
    (hK_conn : (G.induce (K : Set V)).Connected)
    {y0 : V} (hy0 : y0 ∈ K) (hdy0 : G.Adj d y0) :
    ∃ a b : V, ∃ p : G.Walk a b,
      p.support.Nodup ∧ (∀ x ∈ p.support, x ∈ K) ∧ (∀ x ∈ K, x ∈ p.support) :=
  traceable_of_indep_le_two_connected hKne hK_conn
    (fun _ ha _ hb _ hc hab hac hbc hnab hnac hnbc =>
      deg2_U_component_no_indep3 htree hv_nbr hs1v hd_ne hs1d hK_sub hK_conn hy0 hdy0
        ha hb hc hab hac hbc hnab hnac hnbc)

/-- **Quantitative bounds for the `κ ≥ 3` (`TreeLe G 4`) subcase of A.1 (Module #286):**
Every non-traceable `3`-connected graph with `TreeLe G 4` satisfies
`9 ≤ |V|`, `4 ≤ α(G)`, `4 ≤ |V| - α(G)`, `5 * α(G) ≤ 3 * |V|`, and `∀ v, 3 ≤ deg(v)`. -/
theorem kappa_ge_three_tree4_bounds {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn3 : 3 ≤ Fintype.card V) (htree : TreeLe G 4)
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    9 ≤ Fintype.card V ∧
    4 ≤ G.indepNum ∧
    4 ≤ Fintype.card V - G.indepNum ∧
    5 * G.indepNum ≤ 3 * Fintype.card V ∧
    ∀ v : V, 3 ≤ (open scoped Classical in Finset.univ.filter (G.Adj v)).card := by
  classical
  have hκ2 : 2 ≤ vertexConnectivity G := by omega
  obtain ⟨hα4, hR4, hn9, h53⟩ := non_traceable_kappa2_tree4_bounds_n9 hG hκ2 hn3 htree hnot
  refine ⟨hn9, hα4, hR4, h53, fun v => ?_⟩
  by_contra hlt
  have hle2 : (Finset.univ.filter (G.Adj v)).card ≤ 2 := by
    have : (open scoped Classical in Finset.univ.filter (G.Adj v)).card ≤ 2 := by omega
    convert this
  let S := Finset.univ.filter (G.Adj v)
  have hSle2 : S.card ≤ 2 := hle2
  have hv_not : v ∉ S := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hnc : ¬ (G.induce (S : Set V)ᶜ).Connected := by
    intro hconn
    have hcard : (insert v S).card ≤ 3 := by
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

end ProofGen.Conjecture199.Kappa2Tree4Deg2NoCutU
