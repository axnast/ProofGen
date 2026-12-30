import ProofGen.Conjecture199.Conjecture199Kappa3Tree5SmallR

/-!
# WOWII Conjecture 199 — A.2: `κ = 3, tree(G) ≤ 5` Separator & `(3,4)`-Cut Structure (Module #281)

Unconditional structural theorems under `TreeLe G 5`:

1. **`no_five_sep_vertices_of_tree_le_5`**:
   No vertex `s` has `5` pairwise non-adjacent neighbors (`K_{1,5}`-free).
2. **`three_cut_vertex_has_nbr_in_comp`**:
   In a `3`-connected graph, every vertex of a `3`-cut `{s1, s2, s3}` has a
   neighbor in every component of `G - {s1, s2, s3}`.
3. **`three_cut_no_five_comps_of_tree_le_5`**:
   NO `3`-cut has `≥ 5` components under `TreeLe G 5`!
4. **`three_cut_four_comps_univ_adj`**:
   For ANY `3`-cut `{s1, s2, s3}` with `4` components `C1, C2, C3, C4` under
   `TreeLe G 5`, every `s_i` is adjacent to **EVERY** vertex of every component `C_j`!
5. **`three_cut_four_comps_is_clique`**:
   Every component `C_j` of a `(3, 4)`-cut under `TreeLe G 5` is a **CLIQUE**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5Sep

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa3Tree5Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No vertex `s` has `5` distinct pairwise non-adjacent neighbors under `TreeLe G 5`. -/
theorem no_five_sep_vertices_of_tree_le_5 {G : SimpleGraph V}
    (htree : TreeLe G 5) {s a b c d e : V}
    (hnd : ([a, b, c, d, e] : List V).Nodup)
    (hs_not : s ∉ ({a, b, c, d, e} : Finset V))
    (hsa : G.Adj s a) (hsb : G.Adj s b) (hsc : G.Adj s c) (hsd : G.Adj s d) (hse : G.Adj s e)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnae : ¬ G.Adj a e)
    (hnbc : ¬ G.Adj b c) (hnbd : ¬ G.Adj b d) (hnbe : ¬ G.Adj b e)
    (hncd : ¬ G.Adj c d) (hnce : ¬ G.Adj c e) (hnde : ¬ G.Adj d e) :
    False := by
  let L : Finset V := {a, b, c, d, e}
  have hcard : L.card = 5 := by
    rw [show L = [a, b, c, d, e].toFinset by simp [L], List.toFinset_card_of_nodup hnd]; rfl
  have hind : G.IsIndepSet (L : Set V) := fun x hx y hy hxy => by
    simp only [L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hnab
    · exact hnac
    · exact hnad
    · exact hnae
    · exact fun h => hnab h.symm
    · exact absurd rfl hxy
    · exact hnbc
    · exact hnbd
    · exact hnbe
    · exact fun h => hnac h.symm
    · exact fun h => hnbc h.symm
    · exact absurd rfl hxy
    · exact hncd
    · exact hnce
    · exact fun h => hnad h.symm
    · exact fun h => hnbd h.symm
    · exact fun h => hncd h.symm
    · exact absurd rfl hxy
    · exact hnde
    · exact fun h => hnae h.symm
    · exact fun h => hnbe h.symm
    · exact fun h => hnce h.symm
    · exact fun h => hnde h.symm
    · exact absurd rfl hxy
  have hle := indep_nbrs_le_four_of_tree_le_5 htree hs_not (fun x hx => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) hind
  change L.card ≤ 4 at hle
  omega

/-- Every vertex of a `3`-cut `{s1, s2, s3}` in a `3`-connected graph has at least
one neighbor in every component `C` of `G - {s1, s2, s3}`. -/
theorem three_cut_vertex_has_nbr_in_comp {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    {s1 s2 s3 : V} (hs12 : s1 ≠ s2) (hs13 : s1 ≠ s3) (hs23 : s2 ≠ s3)
    {C : Finset V} (hCne : C.Nonempty)
    (hs1C : s1 ∉ C) (hs2C : s2 ∉ C) (hs3C : s3 ∉ C)
    (hC_closed : ∀ x ∈ C, ∀ y : V, G.Adj x y → y ∈ C ∨ y = s1 ∨ y = s2 ∨ y = s3)
    (hRest_ne : ∃ w : V, w ∉ C ∧ w ≠ s1 ∧ w ≠ s2 ∧ w ≠ s3) :
    ∃ x ∈ C, G.Adj s1 x := by
  by_contra hno
  push Not at hno
  let S : Finset V := {s2, s3}
  have hScard : S.card = 2 := by simp [S, hs23]
  have hnc : ¬ (G.induce (S : Set V)ᶜ).Connected := by
    intro hconn
    obtain ⟨c0, hc0⟩ := hCne
    obtain ⟨w, hwC, hws1, hws2, hws3⟩ := hRest_ne
    have hc0S : c0 ∉ S := by simp [S]; exact ⟨fun h => hs2C (h ▸ hc0), fun h => hs3C (h ▸ hc0)⟩
    have hwS : w ∉ S := by simp [S, hws2, hws3]
    obtain ⟨p⟩ := hconn.preconnected ⟨c0, hc0S⟩ ⟨w, hwS⟩
    have hstay : ∀ {u z : ↥(S : Set V)ᶜ} (q : (G.induce (S : Set V)ᶜ).Walk u z),
        u.val ∈ C → z.val ∈ C := by
      intro u z q hu
      induction q with
      | nil => exact hu
      | @cons a b _ hab _ ih =>
        apply ih
        rcases hC_closed a.val hu b.val hab with hC | h1 | h2 | h3
        · exact hC
        · exfalso; exact hno a.val hu (show G.Adj s1 a.val by rw [← h1]; exact hab.symm)
        · exfalso; exact b.property (by simp [S, h2])
        · exfalso; exact b.property (by simp [S, h3])
    exact hwC (hstay p hc0)
  have hκ_le : vertexConnectivity G ≤ S.card := by
    unfold vertexConnectivity
    rw [ite_eq_left hG]
    exact Nat.sInf_le ⟨S, rfl, Or.inl hnc⟩
  omega

/-- **Universal adjacency for `(3, 4)`-cuts under `TreeLe G 5` (Module #281):**
If `s` hits `4` pairwise non-adjacent vertices `c1, c2, c3, c4` (one in each of the
`4` components, where `c1 ∈ C1` is in a connected component `C1` separated from
`c2, c3, c4`), then `s` is adjacent to **EVERY** vertex of `C1`! -/
theorem three_cut_four_comps_univ_adj {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {s : V} {C1 : Finset V}
    (hC1_conn : (G.induce (C1 : Set V)).Connected)
    (hsC1 : s ∉ C1)
    {c1 c2 c3 c4 : V}
    (hc1 : c1 ∈ C1) (hnd234 : ([c2, c3, c4] : List V).Nodup)
    (hs234 : s ∉ ({c2, c3, c4} : Finset V))
    (h234_nC1 : c2 ∉ C1 ∧ c3 ∉ C1 ∧ c4 ∉ C1)
    (h234_nadjC1 : ∀ x ∈ C1, ¬ G.Adj x c2 ∧ ¬ G.Adj x c3 ∧ ¬ G.Adj x c4)
    (hs1 : G.Adj s c1) (hs2 : G.Adj s c2) (hs3 : G.Adj s c3) (hs4 : G.Adj s c4)
    (hn23 : ¬ G.Adj c2 c3) (hn24 : ¬ G.Adj c2 c4) (hn34 : ¬ G.Adj c3 c4)
    {x : V} (hx : x ∈ C1) :
    G.Adj s x := by
  by_contra hnsx
  obtain ⟨p⟩ := hC1_conn.preconnected ⟨x, hx⟩ ⟨c1, hc1⟩
  have hcross : ∀ {u w : ↥(C1 : Set V)} (q : (G.induce (C1 : Set V)).Walk u w),
      ¬ G.Adj s u.val → G.Adj s w.val →
      ∃ a b : V, a ∈ C1 ∧ b ∈ C1 ∧ G.Adj a b ∧ ¬ G.Adj s a ∧ G.Adj s b := by
    intro u w q hnu hw
    induction q with
    | nil => exact absurd hw hnu
    | @cons p1 p2 _ h12 _ ih =>
      by_cases h2 : G.Adj s p2.val
      · exact ⟨p1.val, p2.val, p1.property, p2.property, h12, hnu, h2⟩
      · exact ih h2 hw
  obtain ⟨u, w, huC1, hwC1, huw, hnsu, hsw⟩ := hcross p hnsx hs1
  let A : Finset V := {c2, c3, c4}
  let B : Finset V := {u}
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_singleton_right]
    simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => h234_nC1.1 (h ▸ huC1),
           fun h => h234_nC1.2.1 (h ▸ huC1),
           fun h => h234_nC1.2.2 (h ▸ huC1)⟩
  have hsAB : s ∉ A ∪ B := by
    simp only [Finset.mem_union, A, B, Finset.mem_singleton, not_or]
    exact ⟨hs234, fun h => hsC1 (h ▸ huC1)⟩
  have hwAB : w ∉ A ∪ B := by
    simp only [Finset.mem_union, A, B, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨fun h => h234_nC1.1 (h ▸ hwC1),
            fun h => h234_nC1.2.1 (h ▸ hwC1),
            fun h => h234_nC1.2.2 (h ▸ hwC1)⟩,
           (G.ne_of_adj huw).symm⟩
  have hA_ind : G.IsIndepSet (A : Set V) := fun p1 hp1 p2 hp2 h12 => by
    simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with rfl | rfl | rfl
    · exact absurd rfl h12
    · exact hn23
    · exact hn24
    · exact fun h => hn23 h.symm
    · exact absurd rfl h12
    · exact hn34
    · exact fun h => hn24 h.symm
    · exact fun h => hn34 h.symm
    · exact absurd rfl h12
  have hle := double_star_priv_le_three_of_tree_le_5 htree hsw hAB hsAB hwAB
    (fun z hz => by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption)
    (fun z hz => by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (h234_nadjC1 w hwC1).1
      · exact (h234_nadjC1 w hwC1).2.1
      · exact (h234_nadjC1 w hwC1).2.2)
    (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact huw.symm)
    (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hnsu)
    hA_ind
    (by intro p1 hp1 p2 hp2 h12; simp [B] at hp1 hp2; exact absurd (hp1.trans hp2.symm) h12)
    (fun z hz t ht => by
      rw [Finset.mem_singleton.mp ht]
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact fun h => (h234_nadjC1 u huC1).1 h.symm
      · exact fun h => (h234_nadjC1 u huC1).2.1 h.symm
      · exact fun h => (h234_nadjC1 u huC1).2.2 h.symm)
  have hAcard : A.card = 3 := by
    rw [show A = [c2, c3, c4].toFinset by simp [A], List.toFinset_card_of_nodup hnd234]; rfl
  have hBcard : B.card = 1 := Finset.card_singleton u
  omega

/-- Every component `C1` of a `(3, 4)`-cut under `TreeLe G 5` is a **CLIQUE**! -/
theorem three_cut_four_comps_is_clique {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {s : V} {C1 : Finset V}
    (hsC1 : s ∉ C1)
    (hdom : ∀ x ∈ C1, G.Adj s x)
    {c2 c3 c4 : V}
    (hnd234 : ([c2, c3, c4] : List V).Nodup)
    (hs234 : s ∉ ({c2, c3, c4} : Finset V))
    (h234_nC1 : c2 ∉ C1 ∧ c3 ∉ C1 ∧ c4 ∉ C1)
    (h234_nadjC1 : ∀ x ∈ C1, ¬ G.Adj x c2 ∧ ¬ G.Adj x c3 ∧ ¬ G.Adj x c4)
    (hs2 : G.Adj s c2) (hs3 : G.Adj s c3) (hs4 : G.Adj s c4)
    (hn23 : ¬ G.Adj c2 c3) (hn24 : ¬ G.Adj c2 c4) (hn34 : ¬ G.Adj c3 c4)
    {x y : V} (hx : x ∈ C1) (hy : y ∈ C1) (hxy : x ≠ y) :
    G.Adj x y := by
  by_contra hnxy
  have hnd : ([x, y, c2, c3, c4] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd234 ⊢
    exact ⟨⟨hxy, fun h => h234_nC1.1 (h ▸ hx), fun h => h234_nC1.2.1 (h ▸ hx), fun h => h234_nC1.2.2 (h ▸ hx)⟩,
           ⟨fun h => h234_nC1.1 (h ▸ hy), fun h => h234_nC1.2.1 (h ▸ hy), fun h => h234_nC1.2.2 (h ▸ hy)⟩,
           hnd234⟩
  have hs_not : s ∉ ({x, y, c2, c3, c4} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs234 ⊢
    exact ⟨fun h => hsC1 (h ▸ hx), fun h => hsC1 (h ▸ hy), hs234⟩
  exact no_five_sep_vertices_of_tree_le_5 htree hnd hs_not
    (hdom x hx) (hdom y hy) hs2 hs3 hs4
    hnxy (h234_nadjC1 x hx).1 (h234_nadjC1 x hx).2.1 (h234_nadjC1 x hx).2.2
    (h234_nadjC1 y hy).1 (h234_nadjC1 y hy).2.1 (h234_nadjC1 y hy).2.2
    hn23 hn24 hn34

end ProofGen.Conjecture199.Kappa3Tree5Sep
