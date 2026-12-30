import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjKill12

/-!
# WOWII Conjecture 199 — A.1: Complete `K_{1,4}` Characterization of Residual Case 4 (Module #376)

In the remaining residual **Case 4 (`G.Adj s2 b ∧ G.Adj s1 c`)** of **`#375`**
(`hamPath_deg2_adj_3CASE_MASTER`), `K_{1,4}`-freeness immediately forces **five** exact
structural laws simultaneously:

1. **`¬ G.Adj x0 s2`** (`{x0, b, d, v}` around `s2` — using `#374` `x0 ≁ b`, `#367` `x0 ≁ d`, `#350` `b ≁ d`),
2. **`¬ G.Adj y0 s1`** (`{y0, a, c, v}` around `s1` — using `#374` `y0 ≁ c`, `#367` `y0 ≁ a`, `#350` `a ≁ c`),
3. **`G.Adj x0 s1 → G.Adj x0 a`** (`{x0, a, b, v}` around `s1` — using `#374` `x0 ≁ b`, `#365` `a ≁ b`),
4. **`G.Adj y0 s2 → G.Adj y0 d`** (`{y0, c, d, v}` around `s2` — using `#374` `y0 ≁ c`, `#365` `c ≁ d`),
5. **`G.Adj b c`** (`{a, b, c, v}` around `s1` — using `#365` `a ≁ b`, `#350` `a ≁ c`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase4Close

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase4

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma k14 {G : SimpleGraph V} (htree : TreeLe G 4)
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
  have hle := indep_nbrs_le_three_of_tree_le_4 htree hcS hI (fun x hx => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  have hcard : S.card = 4 := by
    change ({x1, x2, x3, x4} : Finset V).card = 4
    rw [Finset.card_insert_of_notMem (by simp [hn12, hn13, hn14]),
        Finset.card_insert_of_notMem (by simp [hn23, hn24]),
        Finset.card_pair hn34]
  omega

/-- **Complete 5-law `K_{1,4}` characterization of Case 4 (`s2~b ∧ s1~c`) (Module #376).** -/
theorem deg2_adj_case4_five_laws {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 x0 y0 a b c d : V}
    (hs1v : G.Adj s1 v) (hs2v : G.Adj s2 v)
    (hs1a : G.Adj s1 a) (hs1b : G.Adj s1 b) (hs1c : G.Adj s1 c)
    (hs2b : G.Adj s2 b) (hs2c : G.Adj s2 c) (hs2d : G.Adj s2 d)
    (hva : ¬ G.Adj a v) (hvb : ¬ G.Adj b v) (hvc : ¬ G.Adj c v) (hvd : ¬ G.Adj d v)
    (hvx0 : ¬ G.Adj x0 v) (hvy0 : ¬ G.Adj y0 v)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d) (hncd : ¬ G.Adj c d)
    (hx0b : ¬ G.Adj x0 b) (hx0c : ¬ G.Adj x0 c) (hx0d : ¬ G.Adj x0 d)
    (hy0a : ¬ G.Adj y0 a) (hy0b : ¬ G.Adj y0 b) (hy0c : ¬ G.Adj y0 c)
    (hnd_x0s2 : ([s2, x0, b, d, v] : List V).Nodup)
    (hnd_y0s1 : ([s1, y0, a, c, v] : List V).Nodup)
    (hnd_x0s1 : ([s1, x0, a, b, v] : List V).Nodup)
    (hnd_y0s2 : ([s2, y0, c, d, v] : List V).Nodup)
    (hnd_bc   : ([s1, a, b, c, v] : List V).Nodup) :
    ¬ G.Adj x0 s2 ∧
    ¬ G.Adj y0 s1 ∧
    (G.Adj x0 s1 → G.Adj x0 a) ∧
    (G.Adj y0 s2 → G.Adj y0 d) ∧
    G.Adj b c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hx0s2
    exact k14 htree hx0s2.symm hs2b hs2d hs2v hx0b hx0d hvx0 hnbd hvb hvd hnd_x0s2
  · intro hy0s1
    exact k14 htree hy0s1.symm hs1a hs1c hs1v hy0a hy0c hvy0 hnac hva hvc hnd_y0s1
  · intro hx0s1
    by_contra hnx0a
    exact k14 htree hx0s1.symm hs1a hs1b hs1v hnx0a hx0b hvx0 hnab hva hvb hnd_x0s1
  · intro hy0s2
    by_contra hny0d
    exact k14 htree hy0s2.symm hs2c hs2d hs2v hy0c hny0d hvy0 hncd hvc hvd hnd_y0s2
  · exact deg2_adj_case4_forces_bc htree hs1a hs1b hs1c hs1v hnab hnac hva hvb hvc hnd_bc

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase4Close
