import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UClose
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Core

/-!
# WOWII Conjecture 199 — A.1: Universal Dominance of `D`-Vertices Hitting `U` (Module #318)

**Nuclear double-star theorem** for `|C1| = 1, s1 ≁ s2` under `TreeLe G 4`:

Whenever `v` is a degree-`2` vertex (`N(v) = {s1, s2}`, `s1 ≠ s2`, `¬ G.Adj s1 s2`),
`d ∈ D = N(s1) ∩ N(s2) \ {v}` hits ANY vertex `y ∈ U = V \ ({v, s1, s2} ∪ N(s1) ∪ N(s2))`:

1. **`deg2_D_hitting_U_adj_A`**:
   **`∀ a ∈ A, G.Adj d a`** (every `d ∈ D` hitting `U` is **universal to `A`**!).
   (Proof: if `¬ G.Adj d a`, then `s1 ~ d` with `A1 = {v, a}` and `A2 = {y}` is a
   forbidden double-star `|A1| + |A2| = 3 > 2`, using `#271` for `y ≁ a`!)
2. **`deg2_D_hitting_U_adj_B`**:
   **`∀ b ∈ B, G.Adj d b`** (by exact `s1 ↔ s2` symmetry, **universal to `B`**!).
3. **`deg2_D_hitting_U_adj_or_both_hit`**:
   For ANY other `d' ∈ D \ {d}`, **either `G.Adj d d'` OR `G.Adj d' y`**!
   (So `d` is universal to ALL of `D \ N(K)` as well!)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2DUUniversal

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Universal `A`-dominance (Module #318):**
Every `d ∈ D` hitting `y ∈ U` is adjacent to EVERY `a ∈ A = N(s1) \ N(s2)`. -/
theorem deg2_D_hitting_U_adj_A {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d y a : V} (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd_ne : d ≠ v ∧ d ≠ s1 ∧ d ≠ s2)
    (hy_ne : y ≠ v ∧ y ≠ s1 ∧ y ≠ s2)
    (ha_ne : a ≠ v ∧ a ≠ s1 ∧ a ≠ s2)
    (hs1d : G.Adj s1 d) (hs2d : G.Adj s2 d)
    (hn1y : ¬ G.Adj s1 y) (hn2y : ¬ G.Adj s2 y)
    (hs1a : G.Adj s1 a) (hn2a : ¬ G.Adj s2 a)
    (hdy : G.Adj d y) :
    G.Adj d a := by
  by_contra hnda
  have hnya : ¬ G.Adj a y :=
    deg2_no_edge_to_non_nbr_of_nonadj_cut htree hs12 hns12
      hv_nbr hvs1 hvs2 ha_ne hy_ne hs1a hn2a hn1y hn2y
  have hndv : ¬ G.Adj d v := fun h => by
    rcases hv_nbr d h.symm with h1 | h2 <;> [exact hd_ne.2.1 h1; exact hd_ne.2.2 h2]
  have hnav : ¬ G.Adj a v := fun h => by
    rcases hv_nbr a h.symm with h1 | h2 <;> [exact ha_ne.2.1 h1; exact ha_ne.2.2 h2]
  have hnyv : ¬ G.Adj y v := fun h => by
    rcases hv_nbr y h.symm with h1 | h2 <;> [exact hy_ne.2.1 h1; exact hy_ne.2.2 h2]
  have hya_ne : y ≠ a := fun h => hn1y (h ▸ hs1a)
  let A1 : Finset V := {v, a}
  let A2 : Finset V := {y}
  have hdisjA : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [A1, A2, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    subst hx2
    rcases hx1 with h | h
    · exact hy_ne.1 h
    · exact hya_ne h
  have hs1_not : s1 ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨G.ne_of_adj hvs1, ha_ne.2.1.symm⟩, hy_ne.2.1.symm⟩
  have hd_not : d ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨hd_ne.1, fun h => hn2a (h ▸ hs2d)⟩, G.ne_of_adj hdy⟩
  have hI_indep : G.IsIndepSet ((A1 ∪ A2 : Finset V) : Set V) := by
    intro x hx z hz hxz hadj
    simp only [Finset.mem_coe, A1, A2, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx hz
    rcases hx with (rfl | rfl) | rfl <;> rcases hz with (rfl | rfl) | rfl
    · exact hxz rfl
    · exact hnav hadj.symm
    · exact hnyv hadj.symm
    · exact hnav hadj
    · exact hxz rfl
    · exact hnya hadj
    · exact hnyv hadj
    · exact hnya hadj.symm
    · exact hxz rfl
  have hle := double_star_priv_le_two_of_tree_le_4 htree hs1d hdisjA
    hs1_not hd_not hI_indep
    (fun x hx => by
      simp only [A1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hvs1; exact hs1a])
    (fun x hx => by
      simp only [A1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hndv; exact hnda])
    (fun x hx => by
      simp only [A2, Finset.mem_singleton] at hx; subst hx; exact hdy)
    (fun x hx => by
      simp only [A2, Finset.mem_singleton] at hx; subst hx; exact hn1y)
  have hc1 : A1.card = 2 := Finset.card_pair ha_ne.1.symm
  have hc2 : A2.card = 1 := Finset.card_singleton y
  omega

/-- **Universal `B`-dominance (Module #318):**
Exact `s1 ↔ s2` symmetry — every `d ∈ D` hitting `y ∈ U` is adjacent to EVERY
`b ∈ B = N(s2) \ N(s1)`. -/
theorem deg2_D_hitting_U_adj_B {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d y b : V} (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd_ne : d ≠ v ∧ d ≠ s1 ∧ d ≠ s2)
    (hy_ne : y ≠ v ∧ y ≠ s1 ∧ y ≠ s2)
    (hb_ne : b ≠ v ∧ b ≠ s1 ∧ b ≠ s2)
    (hs1d : G.Adj s1 d) (hs2d : G.Adj s2 d)
    (hn1y : ¬ G.Adj s1 y) (hn2y : ¬ G.Adj s2 y)
    (hs2b : G.Adj s2 b) (hn1b : ¬ G.Adj s1 b)
    (hdy : G.Adj d y) :
    G.Adj d b :=
  deg2_D_hitting_U_adj_A htree hs12.symm (fun h => hns12 h.symm)
    hvs2 hvs1 (fun w hw => (hv_nbr w hw).symm)
    ⟨hd_ne.1, hd_ne.2.2, hd_ne.2.1⟩
    ⟨hy_ne.1, hy_ne.2.2, hy_ne.2.1⟩
    ⟨hb_ne.1, hb_ne.2.2, hb_ne.2.1⟩
    hs2d hs1d hn2y hn1y hs2b hn1b hdy

/-- **`D`-dichotomy for any `d ∈ D` hitting `y ∈ U` (Module #318):**
For any other `d' ∈ D \ {d}`, either **`G.Adj d d'`** or **`G.Adj d' y`**! -/
theorem deg2_D_hitting_U_adj_or_both_hit {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d d' y : V} (hdd' : d ≠ d')
    (hvs1 : G.Adj s1 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd_ne : d ≠ v ∧ d ≠ s1 ∧ d ≠ s2)
    (hd'_ne : d' ≠ v ∧ d' ≠ s1 ∧ d' ≠ s2)
    (hy_ne : y ≠ v ∧ y ≠ s1 ∧ y ≠ s2)
    (hs1d : G.Adj s1 d) (hs1d' : G.Adj s1 d')
    (hn1y : ¬ G.Adj s1 y)
    (hdy : G.Adj d y) :
    G.Adj d d' ∨ G.Adj d' y := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hndd', hnd'y⟩ := hnone
  have hndv : ¬ G.Adj d v := fun h => by
    rcases hv_nbr d h.symm with h1 | h2 <;> [exact hd_ne.2.1 h1; exact hd_ne.2.2 h2]
  have hnd'v : ¬ G.Adj d' v := fun h => by
    rcases hv_nbr d' h.symm with h1 | h2 <;> [exact hd'_ne.2.1 h1; exact hd'_ne.2.2 h2]
  have hnyv : ¬ G.Adj y v := fun h => by
    rcases hv_nbr y h.symm with h1 | h2 <;> [exact hy_ne.2.1 h1; exact hy_ne.2.2 h2]
  have hyd'_ne : y ≠ d' := fun h => hn1y (h ▸ hs1d')
  let A1 : Finset V := {v, d'}
  let A2 : Finset V := {y}
  have hdisjA : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [A1, A2, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    subst hx2
    rcases hx1 with h | h
    · exact hy_ne.1 h
    · exact hyd'_ne h
  have hs1_not : s1 ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨G.ne_of_adj hvs1, hd'_ne.2.1.symm⟩, hy_ne.2.1.symm⟩
  have hd_not : d ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨hd_ne.1, hdd'⟩, G.ne_of_adj hdy⟩
  have hI_indep : G.IsIndepSet ((A1 ∪ A2 : Finset V) : Set V) := by
    intro x hx z hz hxz hadj
    simp only [Finset.mem_coe, A1, A2, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx hz
    rcases hx with (rfl | rfl) | rfl <;> rcases hz with (rfl | rfl) | rfl
    · exact hxz rfl
    · exact hnd'v hadj.symm
    · exact hnyv hadj.symm
    · exact hnd'v hadj
    · exact hxz rfl
    · exact hnd'y hadj
    · exact hnyv hadj
    · exact hnd'y hadj.symm
    · exact hxz rfl
  have hle := double_star_priv_le_two_of_tree_le_4 htree hs1d hdisjA
    hs1_not hd_not hI_indep
    (fun x hx => by
      simp only [A1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hvs1; exact hs1d'])
    (fun x hx => by
      simp only [A1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hndv; exact hndd'])
    (fun x hx => by
      simp only [A2, Finset.mem_singleton] at hx; subst hx; exact hdy)
    (fun x hx => by
      simp only [A2, Finset.mem_singleton] at hx; subst hx; exact hn1y)
  have hc1 : A1.card = 2 := Finset.card_pair hd'_ne.1.symm
  have hc2 : A2.card = 1 := Finset.card_singleton y
  omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2DUUniversal
