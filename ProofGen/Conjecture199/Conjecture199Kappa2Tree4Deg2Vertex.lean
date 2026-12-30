import ProofGen.Conjecture199.Conjecture199Kappa2Tree4CliqueReduce

/-!
# WOWII Conjecture 199 — A.1: Degree-2 Vertex Structure under `TreeLe G 4` (Module #271)

For ANY degree-2 vertex `v` (`N(v) = {s1, s2}`, `s1 ≠ s2`) in a graph `G` with
`TreeLe G 4`, letting `C2 := V \ {v, s1, s2}`:

1. **`deg2_no_indep3_in_s1_nbrs`**:
   `N_{C2}(s1)` contains **NO independent set of size `3`** (`α(N_{C2}(s1)) ≤ 2`)!
   (Else `{v, a, b, c}` is an induced `K₁,₄` centered at `s1` — contradicting #253!)
2. **`deg2_no_edge_to_non_nbr_of_nonadj_cut`**:
   If `¬ G.Adj s1 s2`, then NO private `C2`-neighbor `z` of `s1` (`s1 ~ z, s2 ≁ z`)
   can be adjacent to ANY vertex `y ∈ C2` non-adjacent to both `s1` and `s2`!
   (Else **`s2 — v — s1 — z — y`** is an induced `P₅` — contradicting #253!)
3. **`deg2_no_dist3_from_cut`**:
   Even when `G.Adj s1 s2`, NO vertex `x ∈ C2` non-adjacent to `s1` can be at
   distance `≥ 3` from `s1` via an induced path `z — y — x` (`s1 ~ z, s1 ≁ y, s1 ≁ x`)!
   (Else **`v — s1 — z — y — x`** is an induced `P₅` — contradicting #253!)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4Sep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a degree-2 vertex `v` (`N(v) = {s1, s2}`) under `TreeLe G 4`, no `3`
pairwise non-adjacent neighbors of `s1` can lie outside `{v, s1, s2}`. -/
theorem deg2_no_indep3_in_s1_nbrs {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 a b c : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (ha_ne : a ≠ v ∧ a ≠ s1 ∧ a ≠ s2)
    (hb_ne : b ≠ v ∧ b ≠ s1 ∧ b ≠ s2)
    (hc_ne : c ≠ v ∧ c ≠ s1 ∧ c ≠ s2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs1a : G.Adj s1 a) (hs1b : G.Adj s1 b) (hs1c : G.Adj s1 c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c) :
    False := by
  have hnv : ∀ x : V, x ≠ s1 → x ≠ s2 → ¬ G.Adj v x := fun x h1 h2 ha =>
    (hv_nbr x ha).elim h1 h2
  have hnd : ([v, a, b, c] : List V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨ha_ne.1.symm, hb_ne.1.symm, hc_ne.1.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hab, hac⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hbc
  have hs1_not : s1 ∉ ({v, a, b, c} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(G.ne_of_adj hs1v), ha_ne.2.1.symm, hb_ne.2.1.symm, hc_ne.2.1.symm⟩
  exact no_four_sep_vertices_of_tree_le_4 htree hnd hs1_not
    hs1v hs1a hs1b hs1c
    (hnv a ha_ne.2.1 ha_ne.2.2) (hnv b hb_ne.2.1 hb_ne.2.2) (hnv c hc_ne.2.1 hc_ne.2.2)
    hnab hnac hnbc

/-- If `v` has `N(v) = {s1, s2}` (`s1 ≠ s2`, `¬ G.Adj s1 s2`) under `TreeLe G 4`,
no private neighbor `z` of `s1` (`s1 ~ z, s2 ≁ z`) can be adjacent to any vertex `y`
non-adjacent to both `s1` and `s2` (else `s2 — v — s1 — z — y` is an induced `P₅`). -/
theorem deg2_no_edge_to_non_nbr_of_nonadj_cut {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 z y : V}
    (hs12 : s1 ≠ s2) (hn_s1s2 : ¬ G.Adj s1 s2)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v) (hs2v : G.Adj s2 v)
    (hz_ne : z ≠ v ∧ z ≠ s1 ∧ z ≠ s2)
    (hy_ne : y ≠ v ∧ y ≠ s1 ∧ y ≠ s2)
    (hs1z : G.Adj s1 z) (hn_s2z : ¬ G.Adj s2 z)
    (hn_s1y : ¬ G.Adj s1 y) (hn_s2y : ¬ G.Adj s2 y)
    (hzy : G.Adj z y) :
    False := by
  have hnv : ∀ x : V, x ≠ s1 → x ≠ s2 → ¬ G.Adj v x := fun x h1 h2 ha =>
    (hv_nbr x ha).elim h1 h2
  have hnd : ([s2, v, s1, z, y] : List V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨G.ne_of_adj hs2v, hs12.symm, hz_ne.2.2.symm, hy_ne.2.2.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨(G.ne_of_adj hs1v).symm, hz_ne.1.symm, hy_ne.1.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hz_ne.2.1.symm, hy_ne.2.1.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact G.ne_of_adj hzy
  exact no_induced_p5_of_tree_le_4 htree hs2v hs1v.symm hs1z hzy
    (fun h => hn_s1s2 h.symm) hn_s2z hn_s2y
    (hnv z hz_ne.2.1 hz_ne.2.2) (hnv y hy_ne.2.1 hy_ne.2.2) hn_s1y hnd

/-- For ANY degree-2 vertex `v` (`N(v) = {s1, s2}`) under `TreeLe G 4`, no induced
`2`-edge path `z — y — x` outside `{v, s1, s2}` can have `s1 ~ z, s1 ≁ y, s1 ≁ x`
(else `v — s1 — z — y — x` is an induced `P₅`). -/
theorem deg2_no_dist3_from_cut {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 z y x : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (hz_ne : z ≠ v ∧ z ≠ s1 ∧ z ≠ s2)
    (hy_ne : y ≠ v ∧ y ≠ s1 ∧ y ≠ s2)
    (hx_ne : x ≠ v ∧ x ≠ s1 ∧ x ≠ s2)
    (hs1z : G.Adj s1 z) (hn_s1y : ¬ G.Adj s1 y) (hn_s1x : ¬ G.Adj s1 x)
    (hzy : G.Adj z y) (hyx : G.Adj y x) (hzx_ne : z ≠ x) (hn_zx : ¬ G.Adj z x) :
    False := by
  have hnv : ∀ w : V, w ≠ s1 → w ≠ s2 → ¬ G.Adj v w := fun w h1 h2 ha =>
    (hv_nbr w ha).elim h1 h2
  have hnd : ([v, s1, z, y, x] : List V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨(G.ne_of_adj hs1v).symm, hz_ne.1.symm, hy_ne.1.symm, hx_ne.1.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hz_ne.2.1.symm, hy_ne.2.1.symm, hx_ne.2.1.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨G.ne_of_adj hzy, hzx_ne⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact G.ne_of_adj hyx
  exact no_induced_p5_of_tree_le_4 htree hs1v.symm hs1z hzy hyx
    (hnv z hz_ne.2.1 hz_ne.2.2) (hnv y hy_ne.2.1 hy_ne.2.2) (hnv x hx_ne.2.1 hx_ne.2.2)
    hn_s1y hn_s1x hn_zx hnd

end ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex
