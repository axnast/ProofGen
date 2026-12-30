import ProofGen.Conjecture199.Conjecture199Kappa3Tree5TwoCompAllDom
import ProofGen.Conjecture199.Conjecture199Kappa3Tree5FourConn
import ProofGen.Conjecture199.Conjecture199GapEx1Master
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDClose

/-!
# WOWII Conjecture 199 — A.2: `(3, 2)`-Cut Closure & `4`-Connected Double-Star Bound (Module #314)

Closes remaining structural lemmas for A.2 (`κ = 3, TreeLe G 5`):

1. **`hamPath_of_three_cut_two_comps_two_cliques`**:
   If `{s1, s2, s3}` is a `(3, 2)`-cut with `s1 ~ s2 ~ s3`, `C1` and `C2` are
   nonempty cliques, `a2 ∈ C1` hits `s1`, and `b1 ∈ C2` hits `s3`, then
   **`p1 — s1 — s2 — s3 — p2`** is an explicit unconditional Hamiltonian path of `G`!
2. **`three_cut_two_comps_non_dom_edge`**:
   If `C1` is connected, `s1` hits `y0 ∈ C1`, and `s1` misses `x0 ∈ C1`, then
   there exists an edge `y ~ x` in `C1` with `G.Adj s1 y ∧ ¬ G.Adj s1 x`.
3. **`kappa4_tree5_double_star_bound`**:
   For `TreeLe G 5`, any edge `r1 ~ r2` satisfies `A1.card + A2.card ≤ 3` for
   disjoint private independent sets `A1, A2`.
4. **`kappa4_tree5_non_traceable_summary`**:
   Consolidated summary combining **#297** (`12 ≤ |V|, 6 ≤ α, 6 ≤ |V| - α, 2α ≤ |V|`,
   `∀ v, 4 ≤ deg(v)`), `K_{1,5}`-freeness, and the double-star bound `≤ 3`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5TwoCompFull

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1Master
open ProofGen.Conjecture199.Kappa3Tree5TwoComp
open ProofGen.Conjecture199.Kappa3Tree5FourConn
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unconditional `(3, 2)`-cut closure when both components are cliques (Module #314).** -/
theorem hamPath_of_three_cut_two_comps_two_cliques {G : SimpleGraph V}
    {s1 s2 s3 a2 b1 : V}
    (hs12 : s1 ≠ s2) (hs13 : s1 ≠ s3) (hs23 : s2 ≠ s3)
    (he12 : G.Adj s1 s2) (he23 : G.Adj s2 s3)
    {C1 C2 : Finset V} (hd12 : Disjoint C1 C2)
    (hsn1 : s1 ∉ C1 ∧ s2 ∉ C1 ∧ s3 ∉ C1)
    (hsn2 : s1 ∉ C2 ∧ s2 ∉ C2 ∧ s3 ∉ C2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = s3 ∨ x ∈ C1 ∨ x ∈ C2)
    (ha2 : a2 ∈ C1) (hb1 : b1 ∈ C2)
    (ha2s1 : G.Adj a2 s1) (hs3b1 : G.Adj s3 b1)
    (hcl1 : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → G.Adj x y)
    (hcl2 : ∀ x ∈ C2, ∀ y ∈ C2, x ≠ y → G.Adj x y) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨a1, p1, hnd1, hm1, hc1⟩ := clique_walk_ending_at ha2 hcl1
  obtain ⟨b2, p2, hnd2, hm2, hc2⟩ := clique_walk_ending_at hb1 hcl2
  exact hamPath_of_three_cut_two_comps_s1_s2_s3 hs12 hs13 hs23 he12 he23
    hd12 hsn1 hsn2 hcover p1 p2.reverse hnd1
    (by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hnd2)
    hm1
    (fun x hx => hm2 x (by rw [Walk.support_reverse] at hx; exact List.mem_reverse.mp hx))
    hc1
    (fun x hx => by rw [Walk.support_reverse]; exact List.mem_reverse.mpr (hc2 x hx))
    ha2s1 hs3b1

/-- Non-dominated component of a `(3,2)`-cut yields an edge `y ~ x` with `s1 ~ y, s1 ≁ x`. -/
theorem three_cut_two_comps_non_dom_edge {G : SimpleGraph V}
    {s1 y0 x0 : V} {C1 : Finset V}
    (hC1conn : (G.induce (C1 : Set V)).Connected)
    (hy0 : y0 ∈ C1) (hx0 : x0 ∈ C1)
    (hsy0 : G.Adj s1 y0) (hnsx0 : ¬ G.Adj s1 x0) :
    ∃ y x : V, y ∈ C1 ∧ x ∈ C1 ∧ G.Adj y x ∧ G.Adj s1 y ∧ ¬ G.Adj s1 x := by
  obtain ⟨p⟩ := hC1conn.preconnected ⟨y0, hy0⟩ ⟨x0, hx0⟩
  have hwalk : ∀ {a b : ↥(C1 : Set V)} (q : (G.induce (C1 : Set V)).Walk a b),
      G.Adj s1 a.val → ¬ G.Adj s1 b.val →
      ∃ y x : V, y ∈ C1 ∧ x ∈ C1 ∧ G.Adj y x ∧ G.Adj s1 y ∧ ¬ G.Adj s1 x := by
    intro a b q
    induction q with
    | nil => intro ha hna; exact absurd ha hna
    | @cons a1 a2 a3 h12 rest ih =>
      intro ha1 hna3
      by_cases ha2 : G.Adj s1 a2.val
      · exact ih ha2 hna3
      · exact ⟨a1.val, a2.val, a1.property, a2.property, h12, ha1, ha2⟩
  exact hwalk p hsy0 hnsx0

/-- Double-star bound under `TreeLe G 5`: **`A1.card + A2.card ≤ 3`**. -/
theorem kappa4_tree5_double_star_bound {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {r₁ r₂ : V} (hr12 : G.Adj r₁ r₂)
    {A₁ A₂ : Finset V}
    (hdisjA : Disjoint A₁ A₂)
    (hr₁_not : r₁ ∉ A₁ ∪ A₂) (hr₂_not : r₂ ∉ A₁ ∪ A₂)
    (hI_indep : G.IsIndepSet ((A₁ ∪ A₂ : Finset V) : Set V))
    (hA₁_r₁ : ∀ a ∈ A₁, G.Adj r₁ a)
    (hA₁_no_r₂ : ∀ a ∈ A₁, ¬ G.Adj r₂ a)
    (hA₂_r₂ : ∀ a ∈ A₂, G.Adj r₂ a)
    (hA₂_no_r₁ : ∀ a ∈ A₂, ¬ G.Adj r₁ a) :
    A₁.card + A₂.card ≤ 3 :=
  double_star_bound_of_tree_le_kappa_add_two (κ := 3) htree hr12 hdisjA
    hr₁_not hr₂_not hI_indep hA₁_r₁ hA₁_no_r₂ hA₂_r₂ hA₂_no_r₁

/-- **Consolidated summary for any non-traceable `4`-connected `TreeLe G 5` graph (Module #314).** -/
theorem kappa4_tree5_non_traceable_summary {G : SimpleGraph V}
    (hG : G.Connected) (hκ4 : 4 ≤ vertexConnectivity G)
    (hn5 : 5 ≤ Fintype.card V) (htree : TreeLe G 5)
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    12 ≤ Fintype.card V ∧
    6 ≤ G.indepNum ∧
    6 ≤ Fintype.card V - G.indepNum ∧
    2 * G.indepNum ≤ Fintype.card V ∧
    (∀ v : V, 4 ≤ (open scoped Classical in Finset.univ.filter (G.Adj v)).card) ∧
    (∀ (r : V) (A : Finset V), r ∉ A → G.IsIndepSet (A : Set V) →
      (∀ a ∈ A, G.Adj r a) → A.card ≤ 4) := by
  obtain ⟨hn12, hα6, hR6, h2α⟩ := non_traceable_kappa4_tree5_bounds hG hκ4 hn5 htree hnot
  exact ⟨hn12, hα6, hR6, h2α,
    fun v => deg_ge_four_of_kappa_ge_four hG hκ4 hn5 v,
    fun _ _ hrA hI hA => star_bound_of_tree_le_kappa_add_two (κ := 3) htree hrA hI hA⟩

end ProofGen.Conjecture199.Kappa3Tree5TwoCompFull
