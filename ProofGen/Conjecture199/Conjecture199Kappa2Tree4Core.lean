import ProofGen.Conjecture199.Conjecture199GapEx1TreeBound

/-!
# WOWII Conjecture 199 — A.1 Core: `κ = 2, tree(G) ≤ 4` Forbidden Induced Trees (Module #253)

Establishes the unconditional induced-tree-of-size-5 exclusions under
`TreeLe G 4` (using `GapEx1TreeBound`, zero `sorry`, zero custom axioms):

1. **`p5_is_induced_tree`**: any 5 distinct vertices `v0, v1, v2, v3, v4` forming
   an induced `P₅` (`v0 - v1 - v2 - v3 - v4`, no chords) induce a tree of size 5.
2. **`no_induced_p5_of_tree_le_4`**: `TreeLe G 4` forbids every induced `P₅`.
3. **`indep_nbrs_le_three_of_tree_le_4`**: under `TreeLe G 4`, every vertex `r`
   has at most `3` neighbors in any independent set `A` (`r ∉ A`).
4. **`double_star_priv_le_two_of_tree_le_4`**: under `TreeLe G 4`, any adjacent
   pair `r1 ~ r2` with disjoint private `I`-neighbor sets `A1, A2` satisfies
   `A1.card + A2.card ≤ 2`.
5. **`no_nonadj_p5_in_indep_of_tree_le_4`**: for independent `{a, b, c}` and
   non-adjacent `r1, r2` outside `{a, b, c}` with `r1 ~ {a, c}`, `r2 ~ {c, b}`,
   `r1 ≁ b`, `r2 ≁ a`, `TreeLe G 4` yields `False` (induced `P₅`).
6. **`no_single_dominator_of_indep4`**: under `TreeLe G 4`, no vertex `r` is
   adjacent to all `4` vertices of a `4`-element independent set `I` (`r ∉ I`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Core

open SimpleGraph ProofGen.Conjecture199.GapEx1TreeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any 5 distinct vertices forming an induced `P₅` (`v0 - v1 - v2 - v3 - v4`, no chords)
induce a tree of size 5. -/
theorem p5_is_induced_tree {G : SimpleGraph V}
    {v0 v1 v2 v3 v4 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h02 : ¬ G.Adj v0 v2) (h03 : ¬ G.Adj v0 v3) (h04 : ¬ G.Adj v0 v4)
    (h13 : ¬ G.Adj v1 v3) (h14 : ¬ G.Adj v1 v4) (h24 : ¬ G.Adj v2 v4)
    (hnd : ([v0, v1, v2, v3, v4] : List V).Nodup) :
    IsInducedTree G ({v0, v1, v2, v3, v4} : Finset V) := by
  let S : Finset V := {v0, v1, v2, v3, v4}
  let H := G.induce (S : Set V)
  let x0 : (S : Set V) := ⟨v0, by simp [S]⟩
  let x1 : (S : Set V) := ⟨v1, by simp [S]⟩
  let x2 : (S : Set V) := ⟨v2, by simp [S]⟩
  let x3 : (S : Set V) := ⟨v3, by simp [S]⟩
  let x4 : (S : Set V) := ⟨v4, by simp [S]⟩
  have hmem : ∀ z : (S : Set V), z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 := by
    intro ⟨w, hw⟩
    have hw' : w ∈ S := hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hconn : H.Connected := by
    have : Nonempty (S : Set V) := ⟨x0⟩
    have hto : ∀ z : (S : Set V), H.Reachable z x0 := fun z => by
      rcases hmem z with rfl | rfl | rfl | rfl | rfl
      · exact Reachable.refl _
      · exact (show H.Adj x1 x0 from h01.symm).reachable
      · exact (show H.Adj x2 x1 from h12.symm).reachable.trans
          (show H.Adj x1 x0 from h01.symm).reachable
      · exact (show H.Adj x3 x2 from h23.symm).reachable.trans
          ((show H.Adj x2 x1 from h12.symm).reachable.trans
            (show H.Adj x1 x0 from h01.symm).reachable)
      · exact (show H.Adj x4 x3 from h34.symm).reachable.trans
          ((show H.Adj x3 x2 from h23.symm).reachable.trans
            ((show H.Adj x2 x1 from h12.symm).reachable.trans
              (show H.Adj x1 x0 from h01.symm).reachable))
    exact ⟨fun a b => (hto a).trans (hto b).symm⟩
  have hdeg1_x0 : ∀ y : (S : Set V), H.Adj x0 y → y = x1 := fun y hy => by
    rcases hmem y with rfl | rfl | rfl | rfl | rfl
    · exact absurd hy (H.loopless.irrefl _)
    · rfl
    · exact absurd hy h02
    · exact absurd hy h03
    · exact absurd hy h04
  have hdeg1_x4 : ∀ y : (S : Set V), H.Adj x4 y → y = x3 := fun y hy => by
    rcases hmem y with rfl | rfl | rfl | rfl | rfl
    · exact absurd hy.symm h04
    · exact absurd hy.symm h14
    · exact absurd hy.symm h24
    · rfl
    · exact absurd hy (H.loopless.irrefl _)
  have hno_x0_in_cyc : ∀ {w : (S : Set V)} (c : H.Walk w w), c.IsCycle → x0 ∉ c.support := by
    intro w c hc hm
    let c' := c.rotate x0 hm
    have hc' : c'.IsCycle := hc.rotate hm
    have h1 := hdeg1_x0 c'.snd (c'.adj_snd hc'.not_nil)
    have h2 := hdeg1_x0 c'.penultimate (c'.adj_penultimate hc'.not_nil).symm
    exact hc'.snd_ne_penultimate (h1.trans h2.symm)
  have hno_x4_in_cyc : ∀ {w : (S : Set V)} (c : H.Walk w w), c.IsCycle → x4 ∉ c.support := by
    intro w c hc hm
    let c' := c.rotate x4 hm
    have hc' : c'.IsCycle := hc.rotate hm
    have h1 := hdeg1_x4 c'.snd (c'.adj_snd hc'.not_nil)
    have h2 := hdeg1_x4 c'.penultimate (c'.adj_penultimate hc'.not_nil).symm
    exact hc'.snd_ne_penultimate (h1.trans h2.symm)
  have hacyc : H.IsAcyclic := by
    intro w c hc
    have h0 := hno_x0_in_cyc c hc
    have h4 := hno_x4_in_cyc c hc
    have hno_x1 : ∀ y : (S : Set V), y ≠ x0 → H.Adj x1 y → y = x2 := fun y hne hy => by
      rcases hmem y with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact absurd hy (H.loopless.irrefl _)
      · rfl
      · exact absurd hy h13
      · exact absurd hy h14
    have hno_x1_in_cyc : x1 ∉ c.support := fun hm => by
      let c' := c.rotate x1 hm
      have hc' : c'.IsCycle := hc.rotate hm
      have hsnd_ne : c'.snd ≠ x0 := fun he =>
        hno_x0_in_cyc c' hc' (he ▸ Walk.getVert_mem_support c' 1)
      have hpen_ne : c'.penultimate ≠ x0 := fun he =>
        hno_x0_in_cyc c' hc' (he ▸ Walk.getVert_mem_support c' (c'.length - 1))
      have h1 := hno_x1 c'.snd hsnd_ne (c'.adj_snd hc'.not_nil)
      have h2 := hno_x1 c'.penultimate hpen_ne (c'.adj_penultimate hc'.not_nil).symm
      exact hc'.snd_ne_penultimate (h1.trans h2.symm)
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hndc : c.support.tail.Nodup := hc.support_nodup
    have hsub : ∀ u ∈ c.support.tail, u = x2 ∨ u = x3 := fun u hu => by
      have hm : u ∈ c.support := List.mem_of_mem_tail hu
      rcases hmem u with rfl | rfl | rfl | rfl | rfl
      · exact absurd hm h0
      · exact absurd hm hno_x1_in_cyc
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hm h4
    have hcard_le : c.support.tail.toFinset.card ≤ ({x2, x3} : Finset (S : Set V)).card := by
      apply Finset.card_le_card; intro u hu
      simp only [List.mem_toFinset] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hsub u hu
    rw [List.toFinset_card_of_nodup hndc, List.length_tail, Walk.length_support] at hcard_le
    have h2 : ({x2, x3} : Finset (S : Set V)).card ≤ 2 := Finset.card_le_two
    omega
  exact ⟨hconn, hacyc⟩

/-- Under `TreeLe G 4`, no induced `P₅` exists. -/
theorem no_induced_p5_of_tree_le_4 {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v0 v1 v2 v3 v4 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h02 : ¬ G.Adj v0 v2) (h03 : ¬ G.Adj v0 v3) (h04 : ¬ G.Adj v0 v4)
    (h13 : ¬ G.Adj v1 v3) (h14 : ¬ G.Adj v1 v4) (h24 : ¬ G.Adj v2 v4)
    (hnd : ([v0, v1, v2, v3, v4] : List V).Nodup) :
    False := by
  have hle := htree {v0, v1, v2, v3, v4}
    (p5_is_induced_tree h01 h12 h23 h34 h02 h03 h04 h13 h14 h24 hnd)
  have hcard : ({v0, v1, v2, v3, v4} : Finset V).card = 5 := by
    have := List.toFinset_card_of_nodup hnd
    simpa [List.toFinset_cons] using this
  omega

/-- Under `TreeLe G 4`, every vertex `r` has at most `3` neighbors in any
independent set `A` (`r ∉ A`). -/
theorem indep_nbrs_le_three_of_tree_le_4 {G : SimpleGraph V}
    (htree : TreeLe G 4) {r : V} {A : Finset V}
    (hrA : r ∉ A) (hA_indep : G.IsIndepSet (A : Set V))
    (hr_adj : ∀ a ∈ A, G.Adj r a) :
    A.card ≤ 3 := by
  have := card_indep_nbrs_le_of_tree_le htree hrA hA_indep hr_adj
  omega

/-- Under `TreeLe G 4`, any adjacent pair `r1 ~ r2` with disjoint private
`I`-neighbor sets `A1, A2` satisfies `A1.card + A2.card ≤ 2`. -/
theorem double_star_priv_le_two_of_tree_le_4 {G : SimpleGraph V}
    (htree : TreeLe G 4) {r1 r2 : V} (hr12 : G.Adj r1 r2)
    {A1 A2 : Finset V}
    (hdisjA : Disjoint A1 A2)
    (hr1_not : r1 ∉ A1 ∪ A2) (hr2_not : r2 ∉ A1 ∪ A2)
    (hI_indep : G.IsIndepSet ((A1 ∪ A2 : Finset V) : Set V))
    (hA1_r1 : ∀ a ∈ A1, G.Adj r1 a) (hA1_no_r2 : ∀ a ∈ A1, ¬ G.Adj r2 a)
    (hA2_r2 : ∀ a ∈ A2, G.Adj r2 a) (hA2_no_r1 : ∀ a ∈ A2, ¬ G.Adj r1 a) :
    A1.card + A2.card ≤ 2 := by
  by_contra hgt
  exact no_large_symdiff_edge_of_tree_le htree (G.ne_of_adj hr12) hdisjA hr1_not hr2_not
    hI_indep hA1_r1 hA1_no_r2 hA2_r2 hA2_no_r1 (by omega) hr12

/-- For independent `{a, b, c}` and non-adjacent `r1, r2 ∉ {a, b, c}` with
`r1 ~ a, r1 ~ c, r2 ~ c, r2 ~ b, r1 ≁ b, r2 ≁ a`, `TreeLe G 4` gives `False`
(via the induced `P₅`: `a - r1 - c - r2 - b`). -/
theorem no_nonadj_p5_in_indep_of_tree_le_4 {G : SimpleGraph V}
    (htree : TreeLe G 4) {a b c r1 r2 : V}
    (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c) (hbc : ¬ G.Adj b c)
    (hr12 : ¬ G.Adj r1 r2)
    (hr1a : G.Adj r1 a) (hr1c : G.Adj r1 c) (hr1b : ¬ G.Adj r1 b)
    (hr2c : G.Adj r2 c) (hr2b : G.Adj r2 b) (hr2a : ¬ G.Adj r2 a)
    (hnd : ([a, r1, c, r2, b] : List V).Nodup) :
    False :=
  no_induced_p5_of_tree_le_4 htree hr1a.symm hr1c hr2c.symm hr2b
    hac (fun h => hr2a h.symm) hab hr12 hr1b (fun h => hbc h.symm) hnd

/-- Under `TreeLe G 4`, no vertex `r` dominates a `4`-element independent set `I` (`r ∉ I`). -/
theorem no_single_dominator_of_indep4 {G : SimpleGraph V}
    (htree : TreeLe G 4) {r : V} {I : Finset V}
    (hI4 : I.card = 4) (hrI : r ∉ I)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hdom : ∀ x ∈ I, G.Adj r x) :
    False := by
  have := indep_nbrs_le_three_of_tree_le_4 htree hrI hI_indep hdom
  omega

end ProofGen.Conjecture199.Kappa2Tree4Core
