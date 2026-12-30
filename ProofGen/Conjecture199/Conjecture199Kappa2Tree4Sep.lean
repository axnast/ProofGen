import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Core
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeKappa2

/-!
# WOWII Conjecture 199 — A.1: `κ = 2, tree(G) ≤ 4` Two-Cut Component Structure (Module #254)

Unconditional structural bounds for any `2`-connected graph `G` with `TreeLe G 4`
and any `2`-vertex separator `S = {s1, s2}` (using #253 `Kappa2Tree4Core`, zero
`sorry`, zero custom axioms):

1. **`two_cut_vertex_has_nbr_in_comp`**:
   In any `2`-connected graph `G`, for any `2`-cut `S = {s1, s2}` (`s1 ≠ s2`),
   if `C` is a union of connected components of `G - S` with `C.Nonempty` and
   `(Sᶜ \ C).Nonempty`, then **`s1` has a neighbor in `C`**.
2. **`no_four_sep_vertices_of_tree_le_4`**:
   Under `TreeLe G 4`, **no** `4` pairwise non-adjacent vertices `c0, c1, c2, c3`
   can all be adjacent to the same vertex `s1` (direct `K_{1,4}` contradiction).
3. **`two_cut_three_comps_clique_nbrs`**:
   Under `TreeLe G 4`, if `s1` has neighbors `c1, c2, c3` in `3` pairwise
   anticomplete sets `C1, C2, C3` (`s1 ∉ C1 ∪ C2 ∪ C3`), then `N(s1) ∩ C1` is
   a **clique** (`∀ x y ∈ C1, s1 ~ x → s1 ~ y → x ≠ y → G.Adj x y`).
4. **`two_cut_no_four_comps_of_tree_le_4`**:
   Under `κ(G) = 2` and `TreeLe G 4`, no `2`-cut `S = {s1, s2}` separates `G - S`
   into `4` pairwise anticomplete nonempty closed sets `C0, C1, C2, C3` (i.e.,
   `c(G - S) ≤ 3` for every `2`-cut `S`!).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Sep

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJLemmaVKappa
open ProofGen.Conjecture199.BJS0S8
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a `2`-connected graph `G`, for any `s1 ≠ s2`, every nonempty set `C`
disjoint from `{s1, s2}` that has no edges to `({s1, s2} ∪ C)ᶜ` (when the
complement is nonempty) contains a neighbor of `s1`. -/
theorem two_cut_vertex_has_nbr_in_comp {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    {s1 s2 : V} (hs12 : s1 ≠ s2)
    {C : Finset V} (hCne : C.Nonempty)
    (hs1C : s1 ∉ C) (hs2C : s2 ∉ C)
    (hclosed : ∀ x ∈ C, ∀ y : V, y ∉ C → G.Adj x y → y = s1 ∨ y = s2)
    (hout : ∃ w : V, w ∉ C ∧ w ≠ s1 ∧ w ≠ s2) :
    ∃ x ∈ C, G.Adj s1 x := by
  classical
  have hconn_s2 : (G.induce (({s2} : Finset V) : Set V)ᶜ).Connected :=
    sepGe_of_vertexConnectivity hG rfl {s2} (by rw [Finset.card_singleton]; omega)
  obtain ⟨c0, hc0⟩ := hCne
  obtain ⟨w, hwC, hw1, hw2⟩ := hout
  obtain ⟨p⟩ := hconn_s2.preconnected ⟨c0, by simp [show c0 ≠ s2 from fun h => hs2C (h ▸ hc0)]⟩
    ⟨w, by simp [hw2]⟩
  -- Find the first vertex along `p` that leaves `C`; it must be `s1`!
  have hfind : ∀ {a b : ↥((({s2} : Finset V) : Set V)ᶜ)}
      (q : (G.induce (({s2} : Finset V) : Set V)ᶜ).Walk a b),
      a.val ∈ C → b.val ∉ C → ∃ x ∈ C, G.Adj s1 x := by
    intro a b q ha hb
    induction q with
    | nil => exact absurd ha hb
    | @cons u v _ huv q' ih =>
      by_cases hvC : v.val ∈ C
      · exact ih hvC hb
      · have hne2 : v.val ≠ s2 := by simpa using v.property
        have hv1 : v.val = s1 := (hclosed u.val ha v.val hvC huv).resolve_right hne2
        exact ⟨u.val, ha, hv1 ▸ huv.symm⟩
  exact hfind p hc0 hwC

/-- Under `TreeLe G 4`, no vertex `s1` is adjacent to `4` distinct pairwise
non-adjacent vertices `c0, c1, c2, c3` (direct `K_{1,4}` contradiction). -/
theorem no_four_sep_vertices_of_tree_le_4 {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 c0 c1 c2 c3 : V}
    (hnd : ([c0, c1, c2, c3] : List V).Nodup)
    (hs1 : s1 ∉ ({c0, c1, c2, c3} : Finset V))
    (ha0 : G.Adj s1 c0) (ha1 : G.Adj s1 c1) (ha2 : G.Adj s1 c2) (ha3 : G.Adj s1 c3)
    (hn01 : ¬ G.Adj c0 c1) (hn02 : ¬ G.Adj c0 c2) (hn03 : ¬ G.Adj c0 c3)
    (hn12 : ¬ G.Adj c1 c2) (hn13 : ¬ G.Adj c1 c3) (hn23 : ¬ G.Adj c2 c3) :
    False := by
  let I : Finset V := {c0, c1, c2, c3}
  have hcard : I.card = 4 := by
    have := List.toFinset_card_of_nodup hnd
    simpa [I, List.toFinset_cons] using this
  have hindep : G.IsIndepSet (I : Set V) := by
    intro x hx y hy hxy hadj
    simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact hxy rfl
    · exact hn01 hadj
    · exact hn02 hadj
    · exact hn03 hadj
    · exact hn01 hadj.symm
    · exact hxy rfl
    · exact hn12 hadj
    · exact hn13 hadj
    · exact hn02 hadj.symm
    · exact hn12 hadj.symm
    · exact hxy rfl
    · exact hn23 hadj
    · exact hn03 hadj.symm
    · exact hn13 hadj.symm
    · exact hn23 hadj.symm
    · exact hxy rfl
  have hdom : ∀ x ∈ I, G.Adj s1 x := by
    intro x hx; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  exact no_single_dominator_of_indep4 htree hcard hs1 hindep hdom

/-- Under `TreeLe G 4`, if `s1` has neighbors in `3` pairwise anticomplete
sets `C1, C2, C3` (avoiding `s1`), then `N(s1) ∩ C1` is a **clique**. -/
theorem two_cut_three_comps_clique_nbrs {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 c2 c3 : V} {C1 C2 C3 : Finset V}
    (hs1_1 : s1 ∉ C1) (hs1_2 : s1 ∉ C2) (hs1_3 : s1 ∉ C3)
    (hc2 : c2 ∈ C2) (hc3 : c3 ∈ C3)
    (h12_disj : Disjoint C1 C2) (h13_disj : Disjoint C1 C3) (h23_disj : Disjoint C2 C3)
    (h12_no : ∀ x ∈ C1, ∀ y ∈ C2, ¬ G.Adj x y)
    (h13_no : ∀ x ∈ C1, ∀ y ∈ C3, ¬ G.Adj x y)
    (h23_no : ∀ x ∈ C2, ∀ y ∈ C3, ¬ G.Adj x y)
    (ha2 : G.Adj s1 c2) (ha3 : G.Adj s1 c3)
    {x y : V} (hx : x ∈ C1) (hy : y ∈ C1) (hxy : x ≠ y)
    (hax : G.Adj s1 x) (hay : G.Adj s1 y) :
    G.Adj x y := by
  by_contra hnxy
  have hxc2 : x ≠ c2 := fun h => Finset.disjoint_left.mp h12_disj hx (h ▸ hc2)
  have hxc3 : x ≠ c3 := fun h => Finset.disjoint_left.mp h13_disj hx (h ▸ hc3)
  have hyc2 : y ≠ c2 := fun h => Finset.disjoint_left.mp h12_disj hy (h ▸ hc2)
  have hyc3 : y ≠ c3 := fun h => Finset.disjoint_left.mp h13_disj hy (h ▸ hc3)
  have hc23 : c2 ≠ c3 := fun h => Finset.disjoint_left.mp h23_disj hc2 (h ▸ hc3)
  have hnd : ([x, y, c2, c3] : List V).Nodup := by
    simp [hxy, hxc2, hxc3, hyc2, hyc3, hc23]
  have hs1_not : s1 ∉ ({x, y, c2, c3} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hs1_1 (h ▸ hx), fun h => hs1_1 (h ▸ hy),
           fun h => hs1_2 (h ▸ hc2), fun h => hs1_3 (h ▸ hc3)⟩
  exact no_four_sep_vertices_of_tree_le_4 htree hnd hs1_not hax hay ha2 ha3
    hnxy (h12_no x hx c2 hc2) (h13_no x hx c3 hc3)
    (h12_no y hy c2 hc2) (h13_no y hy c3 hc3) (h23_no c2 hc2 c3 hc3)

/-- **A.1 Two-Cut Component Bound (`c(G - S) ≤ 3`):**
In any `2`-connected graph `G` with `TreeLe G 4`, no `2`-cut `S = {s1, s2}` can
separate `G - S` into `4` pairwise disjoint, pairwise anticomplete nonempty
closed sets `C0, C1, C2, C3`. -/
theorem two_cut_no_four_comps_of_tree_le_4 {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {s1 s2 : V} (hs12 : s1 ≠ s2)
    (C : Fin 4 → Finset V)
    (hne : ∀ i, (C i).Nonempty)
    (hs1 : ∀ i, s1 ∉ C i) (hs2 : ∀ i, s2 ∉ C i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hclosed : ∀ i, ∀ x ∈ C i, ∀ y : V, y ∉ C i → G.Adj x y → y = s1 ∨ y = s2) :
    False := by
  have hpick : ∀ i : Fin 4, ∃ x ∈ C i, G.Adj s1 x := fun i => by
    let j : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := fun h => by
      have := congrArg Fin.val h; dsimp only [j] at this; omega
    obtain ⟨w, hw⟩ := hne j
    have hw_not_i : w ∉ C i := fun h => Finset.disjoint_left.mp (hdisj i j hij) h hw
    exact two_cut_vertex_has_nbr_in_comp hG hκ2 hs12 (hne i) (hs1 i) (hs2 i) (hclosed i)
      ⟨w, hw_not_i, fun h => hs1 j (h ▸ hw), fun h => hs2 j (h ▸ hw)⟩
  obtain ⟨c0, hc0, ha0⟩ := hpick 0
  obtain ⟨c1, hc1, ha1⟩ := hpick 1
  obtain ⟨c2, hc2, ha2⟩ := hpick 2
  obtain ⟨c3, hc3, ha3⟩ := hpick 3
  have hne_ij : ∀ i j : Fin 4, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y :=
    fun i j hij x hx y hy h => Finset.disjoint_left.mp (hdisj i j hij) hx (h ▸ hy)
  have hno_ij : ∀ i j : Fin 4, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y :=
    fun i j hij x hx y hy hadj => by
      have hy_not : y ∉ C i := fun h => Finset.disjoint_left.mp (hdisj i j hij) h hy
      rcases hclosed i x hx y hy_not hadj with rfl | rfl
      · exact hs1 j hy
      · exact hs2 j hy
  have hnd : ([c0, c1, c2, c3] : List V).Nodup := by
    simp [hne_ij 0 1 (by decide) c0 hc0 c1 hc1, hne_ij 0 2 (by decide) c0 hc0 c2 hc2,
          hne_ij 0 3 (by decide) c0 hc0 c3 hc3, hne_ij 1 2 (by decide) c1 hc1 c2 hc2,
          hne_ij 1 3 (by decide) c1 hc1 c3 hc3, hne_ij 2 3 (by decide) c2 hc2 c3 hc3]
  have hs1_not : s1 ∉ ({c0, c1, c2, c3} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hs1 0 (h ▸ hc0), fun h => hs1 1 (h ▸ hc1),
           fun h => hs1 2 (h ▸ hc2), fun h => hs1 3 (h ▸ hc3)⟩
  exact no_four_sep_vertices_of_tree_le_4 htree hnd hs1_not ha0 ha1 ha2 ha3
    (hno_ij 0 1 (by decide) c0 hc0 c1 hc1) (hno_ij 0 2 (by decide) c0 hc0 c2 hc2)
    (hno_ij 0 3 (by decide) c0 hc0 c3 hc3) (hno_ij 1 2 (by decide) c1 hc1 c2 hc2)
    (hno_ij 1 3 (by decide) c1 hc1 c3 hc3) (hno_ij 2 3 (by decide) c2 hc2 c3 hc3)

end ProofGen.Conjecture199.Kappa2Tree4Sep
