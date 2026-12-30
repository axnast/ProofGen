import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjFork

/-!
# WOWII Conjecture 199 — A.1: Exact `K_{1,4}` Kills for Case 4 (`s2~b ∧ s1~c`) of `#368` (Module #372)

In residual **Case 4** of `#368` (`hamPath_deg2_adj_GRAND_MASTER`), where `N(v) = {s1, s2}`,
`s1 ~ a`, `s1 ~ b`, `s2 ~ c`, `s2 ~ d`, **`s2 ~ b`**, and **`s1 ~ c`**:

1. **`deg2_adj_case4_forces_bc`**:
   Because `s1` is adjacent to all four of `{a, b, c, v}` and `v ≁ a, b, c`,
   if `¬ G.Adj a b ∧ ¬ G.Adj a c`, then **`TreeLe G 4` forces `G.Adj b c`**!
2. **`deg2_adj_case4_no_s1d`**:
   If `¬ G.Adj a b ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d`, then **`¬ G.Adj s1 d`**
   (otherwise `{a, b, d, v}` is an induced `K_{1,4}` centered at `s1`)!
3. **`deg2_adj_case4_no_s2a`**:
   Symmetrically, if `¬ G.Adj c d ∧ ¬ G.Adj a d ∧ ¬ G.Adj a c`, then **`¬ G.Adj s2 a`**
   (otherwise `{a, c, d, v}` is an induced `K_{1,4}` centered at `s2`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase4

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma k14_contra {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {center x1 x2 x3 x4 : V}
    (h1 : G.Adj center x1) (h2 : G.Adj center x2) (h3 : G.Adj center x3) (h4 : G.Adj center x4)
    (h12 : ¬ G.Adj x1 x2) (h13 : ¬ G.Adj x1 x3) (h14 : ¬ G.Adj x1 x4)
    (h23 : ¬ G.Adj x2 x3) (h24 : ¬ G.Adj x2 x4) (h34 : ¬ G.Adj x3 x4)
    (hnd : ([center, x1, x2, x3, x4] : List V).Nodup) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hc1, hc2, hc3, hc4⟩, ⟨hn12, hn13, hn14⟩, ⟨hn23, hn24⟩, ⟨hn34, _⟩⟩ := hnd
  let S : Finset V := {x1, x2, x3, x4}
  have hcS : center ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hc1, hc2, hc3, hc4⟩
  have hI : G.IsIndepSet (S : Set V) := by
    intro x hx z hz hxz ha
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hx hz
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
    · exact hxz rfl
    · exact h12 ha
    · exact h13 ha
    · exact h14 ha
    · exact h12 ha.symm
    · exact hxz rfl
    · exact h23 ha
    · exact h24 ha
    · exact h13 ha.symm
    · exact h23 ha.symm
    · exact hxz rfl
    · exact h34 ha
    · exact h14 ha.symm
    · exact h24 ha.symm
    · exact h34 ha.symm
    · exact hxz rfl
  have hle : S.card ≤ 3 :=
    indep_nbrs_le_three_of_tree_le_4 htree hcS hI (fun x hx => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  have hcard : S.card = 4 := by
    show ({x1, x2, x3, x4} : Finset V).card = 4
    rw [Finset.card_insert_of_notMem (by simp [hn12, hn13, hn14]),
        Finset.card_insert_of_notMem (by simp [hn23, hn24]),
        Finset.card_pair hn34]
  omega

/-- **1. In Case 4 (`s1 ~ c`), `{a, b, c, v}` around `s1` forces `G.Adj b c` (Module #372).** -/
theorem deg2_adj_case4_forces_bc {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 a b c v : V}
    (hs1a : G.Adj s1 a) (hs1b : G.Adj s1 b) (hs1c : G.Adj s1 c) (hs1v : G.Adj s1 v)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c)
    (hva : ¬ G.Adj a v) (hvb : ¬ G.Adj b v) (hvc : ¬ G.Adj c v)
    (hnd : ([s1, a, b, c, v] : List V).Nodup) :
    G.Adj b c := by
  by_contra hnbc
  exact k14_contra htree hs1a hs1b hs1c hs1v hnab hnac hva hnbc hvb hvc hnd

/-- **2. In Case 4, `¬ G.Adj a b ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d` rules out `G.Adj s1 d` (Module #372).** -/
theorem deg2_adj_case4_no_s1d {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 a b d v : V}
    (hs1a : G.Adj s1 a) (hs1b : G.Adj s1 b) (hs1v : G.Adj s1 v)
    (hnab : ¬ G.Adj a b) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hva : ¬ G.Adj a v) (hvb : ¬ G.Adj b v) (hvd : ¬ G.Adj d v)
    (hnd : ([s1, a, b, d, v] : List V).Nodup) :
    ¬ G.Adj s1 d := fun hs1d =>
  k14_contra htree hs1a hs1b hs1d hs1v hnab hnad hva hnbd hvb hvd hnd

/-- **3. Symmetric: `¬ G.Adj c d ∧ ¬ G.Adj a d ∧ ¬ G.Adj a c` rules out `G.Adj s2 a` (Module #372).** -/
theorem deg2_adj_case4_no_s2a {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s2 a c d v : V}
    (hs2c : G.Adj s2 c) (hs2d : G.Adj s2 d) (hs2v : G.Adj s2 v)
    (hncd : ¬ G.Adj c d) (hnad : ¬ G.Adj a d) (hnac : ¬ G.Adj a c)
    (hva : ¬ G.Adj a v) (hvc : ¬ G.Adj c v) (hvd : ¬ G.Adj d v)
    (hnd : ([s2, a, c, d, v] : List V).Nodup) :
    ¬ G.Adj s2 a := fun hs2a =>
  k14_contra htree hs2a hs2c hs2d hs2v hnac hnad hva hncd hvc hvd hnd

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase4
