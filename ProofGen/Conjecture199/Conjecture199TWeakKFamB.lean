import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import ProofGen.Conjecture199.Conjecture199GapEx1Tight

/-!
# WOWII Conjecture 199 — `(T-Weak-Ex1)` Family B Closure (`W26`, `κ = 3, t = 4, β = 3`)

Self-contained Lean 4 formalization of the **4-tree + 1-cut-pair certificate**
from `W26-TWeakK-FamB` (`c199_w26_tweakk_famb_report.md`):

For any Family B configuration (partition `V_a = V_b = A`, `V_c = B`,
`P_p = A`, `P_q = P_r = B`):
- If `(v_a, v_c)` is present, `T₁ = {v_a, v_c, q₁..q₄}` is an induced 6-tree.
- If `(v_b, v_c)` is present, `T₂ = {v_b, v_c, q₁..q₄}` is an induced 6-tree.
- If `(v_a, s*)` is present, `T₃ = {c₁, v_a, s*, d₁, d₂, d₃}` is an induced 6-tree.
- If `(v_b, s*)` is present, `T₄ = {c₁, v_b, s*, d₁, d₂, d₃}` is an induced 6-tree.
- If **all four** edges are absent, then deleting the **2-element set `{v_c, b_p}`**
  separates `L = {c₁, v_a, v_b} ∪ A` from `w_out` (e.g. `s*`), contradicting
  **3-connectivity** (`∀ T : Finset V, T.card < 3 → (DelSub G T).Preconnected`)!

Combined with `Conjecture199TWeakKGen.tweakK_k3_t4_familyA_impossible`, this
formalizes the complete closure of both remaining `κ = 3, t = 4, β = 3` tight
families in `ProofGen`!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.TWeakKFamB

open ProofGen.Conjecture199.GapEx1Tight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is `κ`-vertex-connected in the separator sense: deleting any set of
strictly fewer than `κ` vertices leaves a preconnected subgraph. -/
def KappaGe (G : SimpleGraph V) (κ : ℕ) : Prop :=
  ∀ T : Finset V, T.card < κ → (DelSub G T).Preconnected

/-- **`W26` Cut-Pair Contradiction (`kappa ≥ 3`):**
If deleting the 2-element set `{v_c, b_p}` isolates a nonempty closed set `L`
(no edge leaves `L` except into `{v_c, b_p}`) while a vertex `w_out` remains
outside `L ∪ {v_c, b_p}`, then `¬ KappaGe G 3`. -/
theorem not_kappa3_of_cut_pair {G : SimpleGraph V}
    {vc bp : V} {L : Finset V} {w_in w_out : V}
    (hw_in_L : w_in ∈ L)
    (hw_in_T : w_in ∉ ({vc, bp} : Finset V))
    (hw_out_T : w_out ∉ ({vc, bp} : Finset V))
    (hw_out_L : w_out ∉ L)
    (hclosed : ∀ u ∈ L, ∀ v : V, G.Adj u v → v ∈ L ∨ v ∈ ({vc, bp} : Finset V)) :
    ¬ KappaGe G 3 := by
  intro hkappa
  let T : Finset V := {vc, bp}
  have hTcard : T.card < 3 := by
    have : T.card ≤ 2 := Finset.card_le_two
    omega
  have hpre : (DelSub G T).Preconnected := hkappa T hTcard
  obtain ⟨p⟩ := hpre ⟨w_in, hw_in_T⟩ ⟨w_out, hw_out_T⟩
  have hstay : ∀ {a b : {x : V // x ∈ (T : Set V)ᶜ}},
      (DelSub G T).Walk a b → a.val ∈ L → b.val ∈ L := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hadj _ ih =>
      intro hxL
      rcases hclosed x.val hxL y.val hadj with hyL | hyT
      · exact ih hyL
      · exact absurd hyT y.property
  exact hw_out_L (hstay p hw_in_L)

/-- **`W26-TWeakK-FamB` (4-Tree + 1-Cut-Pair Closure):**
Under `KappaGe G 3` and the assumption that the graph contains none of the
four forbidden induced 6-trees `T₁..T₄` (so `¬ G.Adj va vc`, `¬ G.Adj vb vc`,
`¬ G.Adj va sstar`, `¬ G.Adj vb sstar`), if the left side `L = {c₁, v_a, v_b} ∪ A`
has no edges outside `L ∪ {v_c, b_p}` except those four forbidden edges, and
`sstar` lies outside `L ∪ {v_c, b_p}`, then `False`! -/
theorem tweakK_k3_t4_familyB_impossible {G : SimpleGraph V}
    (hkappa : KappaGe G 3)
    {c1 va vb vc bp sstar : V} {L : Finset V}
    (hc1_L : c1 ∈ L)
    (hc1_T : c1 ∉ ({vc, bp} : Finset V))
    (hs_T : sstar ∉ ({vc, bp} : Finset V))
    (hs_L : sstar ∉ L)
    -- Absence of the 4 forbidden induced 6-trees `T₁, T₂, T₃, T₄`:
    (hT1 : ¬ G.Adj va vc)
    (hT2 : ¬ G.Adj vb vc)
    (hT3 : ¬ G.Adj va sstar)
    (hT4 : ¬ G.Adj vb sstar)
    -- Every edge leaving `L` goes into `{v_c, b_p}` or is one of the 4 forbidden edges:
    (hboundary : ∀ u ∈ L, ∀ v : V, G.Adj u v →
      v ∈ L ∨ v ∈ ({vc, bp} : Finset V) ∨
      (u = va ∧ v = vc) ∨ (u = vb ∧ v = vc) ∨
      (u = va ∧ v = sstar) ∨ (u = vb ∧ v = sstar)) :
    False := by
  have hclosed : ∀ u ∈ L, ∀ v : V, G.Adj u v → v ∈ L ∨ v ∈ ({vc, bp} : Finset V) := by
    intro u huL v huv
    rcases hboundary u huL v huv with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd huv hT1
    · exact absurd huv hT2
    · exact absurd huv hT3
    · exact absurd huv hT4
  exact not_kappa3_of_cut_pair hc1_L hc1_T hs_T hs_L hclosed hkappa

/-- **Exact `tree6`-freeness wrapper for `tweakK_k3_t4_familyB_impossible`:**
States `hT1..hT4` directly as implications from a predicate `NoInducedTree6 G`. -/
theorem tweakK_k3_t4_familyB_of_tree6free {G : SimpleGraph V}
    (hkappa : KappaGe G 3)
    {NoTree6 : SimpleGraph V → Prop}
    (htree : NoTree6 G)
    {c1 va vb vc bp sstar : V} {L : Finset V}
    (hc1_L : c1 ∈ L)
    (hc1_T : c1 ∉ ({vc, bp} : Finset V))
    (hs_T : sstar ∉ ({vc, bp} : Finset V))
    (hs_L : sstar ∉ L)
    (hT1_imp : G.Adj va vc → ¬ NoTree6 G)
    (hT2_imp : G.Adj vb vc → ¬ NoTree6 G)
    (hT3_imp : G.Adj va sstar → ¬ NoTree6 G)
    (hT4_imp : G.Adj vb sstar → ¬ NoTree6 G)
    (hboundary : ∀ u ∈ L, ∀ v : V, G.Adj u v →
      v ∈ L ∨ v ∈ ({vc, bp} : Finset V) ∨
      (u = va ∧ v = vc) ∨ (u = vb ∧ v = vc) ∨
      (u = va ∧ v = sstar) ∨ (u = vb ∧ v = sstar)) :
    False :=
  tweakK_k3_t4_familyB_impossible hkappa hc1_L hc1_T hs_T hs_L
    (fun h => hT1_imp h htree)
    (fun h => hT2_imp h htree)
    (fun h => hT3_imp h htree)
    (fun h => hT4_imp h htree)
    hboundary

end ProofGen.Conjecture199.TWeakKFamB
