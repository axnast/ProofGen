import ProofGen.Conjecture199.Conjecture199Kappa3Tree5ThreeCompDomClose
import ProofGen.Conjecture199.Conjecture199GapEx1Master

/-!
# WOWII Conjecture 199 — A.2: Non-Dominated `(3, 3)`-Cut Structure (Module #313)

Unconditional structural theorems for non-dominated components of a `(3, 3)`-cut
`{s1, s2, s3}` under `TreeLe G 5`:

1. **`three_cut_three_comps_non_dom_edge`**:
   If `C1` is connected, `s1` has at least one neighbor in `C1`, and `s1` does
   NOT dominate `C1`, then there exists an edge `y ~ x` inside `C1` such that
   **`G.Adj s1 y ∧ ¬ G.Adj s1 x`**.
2. **`three_cut_three_comps_non_dom_double_star_kill`**:
   Given that edge `s1 ~ y` with `x ∈ C1` (`G.Adj y x ∧ ¬ G.Adj s1 x`), plus
   `c2 ∈ C2, c3 ∈ C3` adjacent to `s1` (no cross edges between `C1, C2, C3`),
   **NO vertex `z ∈ C1` outside `{y, x}` can be simultaneously adjacent to `y`
   and non-adjacent to `s1, x`** (direct `double_star` bound `A1.card + A2.card ≤ 3`
   under `TreeLe G 5`, since `{c2, c3} ⊆ A1` and `{x, z} ⊆ A2` give `2 + 2 = 4 > 3`!).
3. **`three_cut_three_comps_non_dom_priv_clique`**:
   Consequently, **`N_{C1}(y) \ N(s1)` is a CLIQUE**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5ThreeCompNonDom

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1Master

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `C1` is connected, `s1` hits `y0 ∈ C1`, and `s1` misses `x0 ∈ C1`, then
there exists an edge `y ~ x` in `C1` with **`G.Adj s1 y ∧ ¬ G.Adj s1 x`**. -/
theorem three_cut_three_comps_non_dom_edge {G : SimpleGraph V}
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

/-- **Double-star kill for non-dominated `(3, 3)`-cuts (Module #313):**
For any edge `s1 ~ y` with `y ∈ C1`, `c2 ∈ C2, c3 ∈ C3` adjacent to `s1`
(`c2 ≁ c3`, no cross edges from `C1` to `{c2, c3}`), any two distinct vertices
`x, z ∈ C1` adjacent to `y` and non-adjacent to `s1` MUST be adjacent (`G.Adj x z`)! -/
theorem three_cut_three_comps_non_dom_priv_clique {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {s1 y x z c2 c3 : V} {C1 : Finset V}
    (hs1C1 : s1 ∉ C1) (hc2C1 : c2 ∉ C1) (hc3C1 : c3 ∉ C1)
    (hs1c2_ne : s1 ≠ c2) (hs1c3_ne : s1 ≠ c3) (hc23_ne : c2 ≠ c3)
    (hy : y ∈ C1) (hx : x ∈ C1) (hz : z ∈ C1)
    (hxz : x ≠ z)
    (hs1y : G.Adj s1 y) (hs1c2 : G.Adj s1 c2) (hs1c3 : G.Adj s1 c3)
    (hyx : G.Adj y x) (hyz : G.Adj y z)
    (hns1x : ¬ G.Adj s1 x) (hns1z : ¬ G.Adj s1 z)
    (hn23 : ¬ G.Adj c2 c3)
    (hno2 : ∀ u ∈ C1, ¬ G.Adj u c2) (hno3 : ∀ u ∈ C1, ¬ G.Adj u c3) :
    G.Adj x z := by
  by_contra hnxz
  let A1 : Finset V := {c2, c3}
  let A2 : Finset V := {x, z}
  have hdisjA : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [A1, A2, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
    · exact hc2C1 hx
    · exact hc2C1 hz
    · exact hc3C1 hx
    · exact hc3C1 hz
  have hs1_not : s1 ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨hs1c2_ne, hs1c3_ne⟩, ⟨fun h => hs1C1 (h ▸ hx), fun h => hs1C1 (h ▸ hz)⟩⟩
  have hy_not : y ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨fun h => hc2C1 (h ▸ hy), fun h => hc3C1 (h ▸ hy)⟩,
           ⟨G.ne_of_adj hyx, G.ne_of_adj hyz⟩⟩
  have hI_indep : G.IsIndepSet ((A1 ∪ A2 : Finset V) : Set V) := by
    intro u hu v hv huv hadj
    simp only [Finset.mem_coe, A1, A2, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hu hv
    rcases hu with (rfl | rfl) | (rfl | rfl) <;>
      rcases hv with (rfl | rfl) | (rfl | rfl)
    · exact huv rfl
    · exact hn23 hadj
    · exact hno2 _ hx hadj.symm
    · exact hno2 _ hz hadj.symm
    · exact hn23 hadj.symm
    · exact huv rfl
    · exact hno3 _ hx hadj.symm
    · exact hno3 _ hz hadj.symm
    · exact hno2 _ hx hadj
    · exact hno3 _ hx hadj
    · exact huv rfl
    · exact hnxz hadj
    · exact hno2 _ hz hadj
    · exact hno3 _ hz hadj
    · exact hnxz hadj.symm
    · exact huv rfl
  have hle := double_star_bound_of_tree_le_kappa_add_two (κ := 3) htree hs1y hdisjA
    hs1_not hy_not hI_indep
    (fun a ha => by
      simp only [A1, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> [exact hs1c2; exact hs1c3])
    (fun a ha => by
      simp only [A1, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hno2 y hy
      · exact hno3 y hy)
    (fun a ha => by
      simp only [A2, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> [exact hyx; exact hyz])
    (fun a ha => by
      simp only [A2, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> [exact hns1x; exact hns1z])
  have hc1 : A1.card = 2 := Finset.card_pair hc23_ne
  have hc2 : A2.card = 2 := Finset.card_pair hxz
  omega

end ProofGen.Conjecture199.Kappa3Tree5ThreeCompNonDom
