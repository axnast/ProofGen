import ProofGen.Conjecture199.Conjecture199Kappa3Tree5TwoComp
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Close

/-!
# WOWII Conjecture 199 — A.2: `(3, 3)`-Cut Dominated Components Are Traceable (Module #303)

Unconditionally proves that in ANY `(3, 3)`-cut under `TreeLe G 5`, every
connected component `C1` dominated by a cut vertex `s1` (which also hits the
other two components `C2, C3`) has **`α(G[C1]) ≤ 2`** and is therefore
**UNCONDITIONALLY TRACEABLE**!

1. **`three_cut_three_comps_no_indep3_of_dom`**:
   Direct `K_{1,5}` kill: 3 pairwise non-adjacent vertices in `C1` + `c2 ∈ C2` +
   `c3 ∈ C3` give a forbidden `5`-leaf star centered at `s1`.
2. **`three_cut_three_comps_traceable_of_dom`**:
   Combining (1) with **#276** (`traceable_of_indep_le_two_connected`) —
   every dominated connected component `C1` of a `(3, 3)`-cut admits an explicit
   spanning simple path in `G`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5ThreeCompDom

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa3Tree5Sep
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under `TreeLe G 5`, any component `C1` of a `(3,3)`-cut dominated by `s1`
(which also hits `c2 ∈ C2, c3 ∈ C3`) has NO independent set of size `3`. -/
theorem three_cut_three_comps_no_indep3_of_dom {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {s1 c2 c3 : V} {C1 : Finset V}
    (hs1C1 : s1 ∉ C1) (hc2C1 : c2 ∉ C1) (hc3C1 : c3 ∉ C1)
    (hs1c2_ne : s1 ≠ c2) (hs1c3_ne : s1 ≠ c3) (hc23_ne : c2 ≠ c3)
    (hs1c2 : G.Adj s1 c2) (hs1c3 : G.Adj s1 c3) (hn23 : ¬ G.Adj c2 c3)
    (hdom : ∀ x ∈ C1, G.Adj s1 x)
    (hno2 : ∀ x ∈ C1, ¬ G.Adj x c2) (hno3 : ∀ x ∈ C1, ¬ G.Adj x c3)
    {a b c : V} (ha : a ∈ C1) (hb : b ∈ C1) (hc : c ∈ C1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c) :
    False := by
  have hnd : ([a, b, c, c2, c3] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨hab, hac, fun h => hc2C1 (h ▸ ha), fun h => hc3C1 (h ▸ ha)⟩,
           ⟨hbc, fun h => hc2C1 (h ▸ hb), fun h => hc3C1 (h ▸ hb)⟩,
           ⟨fun h => hc2C1 (h ▸ hc), fun h => hc3C1 (h ▸ hc)⟩,
           hc23_ne, by simp⟩
  have hs_not : s1 ∉ ({a, b, c, c2, c3} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hs1C1 (h ▸ ha), fun h => hs1C1 (h ▸ hb),
           fun h => hs1C1 (h ▸ hc), hs1c2_ne, hs1c3_ne⟩
  exact no_five_sep_vertices_of_tree_le_5 htree hnd hs_not
    (hdom a ha) (hdom b hb) (hdom c hc) hs1c2 hs1c3
    hnab hnac (hno2 a ha) (hno3 a ha)
    hnbc (hno2 b hb) (hno3 b hb)
    (hno2 c hc) (hno3 c hc) hn23

/-- **Every dominated connected component `C1` of a `(3,3)`-cut under `TreeLe G 5`
is unconditionally TRACEABLE (Module #303)!** -/
theorem three_cut_three_comps_traceable_of_dom {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {s1 c2 c3 : V} {C1 : Finset V}
    (hC1ne : C1.Nonempty) (hC1conn : (G.induce (C1 : Set V)).Connected)
    (hs1C1 : s1 ∉ C1) (hc2C1 : c2 ∉ C1) (hc3C1 : c3 ∉ C1)
    (hs1c2_ne : s1 ≠ c2) (hs1c3_ne : s1 ≠ c3) (hc23_ne : c2 ≠ c3)
    (hs1c2 : G.Adj s1 c2) (hs1c3 : G.Adj s1 c3) (hn23 : ¬ G.Adj c2 c3)
    (hdom : ∀ x ∈ C1, G.Adj s1 x)
    (hno2 : ∀ x ∈ C1, ¬ G.Adj x c2) (hno3 : ∀ x ∈ C1, ¬ G.Adj x c3) :
    ∃ a b : V, ∃ p : G.Walk a b,
      p.support.Nodup ∧ (∀ x ∈ p.support, x ∈ C1) ∧ (∀ x ∈ C1, x ∈ p.support) :=
  traceable_of_indep_le_two_connected hC1ne hC1conn
    (fun _ ha _ hb _ hc hab hac hbc hnab hnac hnbc =>
      three_cut_three_comps_no_indep3_of_dom htree hs1C1 hc2C1 hc3C1
        hs1c2_ne hs1c3_ne hc23_ne hs1c2 hs1c3 hn23 hdom hno2 hno3
        ha hb hc hab hac hbc hnab hnac hnbc)

end ProofGen.Conjecture199.Kappa3Tree5ThreeCompDom
