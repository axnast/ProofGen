import ProofGen.Conjecture199.Conjecture199Kappa3Tree4DoubleCount

/-!
# WOWII Conjecture 199 — A.1: `κ ≥ 4` Fourteen-Vertex Bound & `R`-Anti-Edge Law (Module #358)

Corollaries of **#356** + **#357** for `κ ≥ 3, TreeLe G 4`:

1. **`kappa4_tree4_non_traceable_fourteen_vertices`**:
   Every hypothetical non-traceable **`4`-connected** `TreeLe G 4` graph satisfies:
   - **`6 ≤ α(G)`**,
   - **`7 · α(G) ≤ 3 · |V|`**, AND
   - **`14 ≤ |V|`**!
   (Proof: `4 · α ≤ κ · α ≤ 3 · (n - α)` by `#357`, and `α ≥ κ + 2 ≥ 6` by `#352`!)
2. **`tree4_no_edge_in_R_of_symdiff_ge_three`**:
   Direct contrapositive of `#356`: for ANY independent set `I` and ANY `r1, r2 ∉ I`,
   if `3 ≤ (N_I(r1) \ N_I(r2)).card + (N_I(r2) \ N_I(r1)).card`, then **`¬ G.Adj r1 r2`**!
3. **`tree4_no_edge_in_R_of_disjoint_nbrs_ge_three`**:
   If `r1, r2 ∉ I` have **disjoint** `I`-neighborhoods (`Disjoint N_I(r1) N_I(r2)`)
   with **`3 ≤ N_I(r1).card + N_I(r2).card`**, then **`¬ G.Adj r1 r2`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4AntiEdge

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa3Tree4Traceable
open ProofGen.Conjecture199.Kappa3Tree4SymDiff
open ProofGen.Conjecture199.Kappa3Tree4DoubleCount

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Fourteen-vertex bound for non-traceable `4`-connected `TreeLe G 4` graphs (Module #358).** -/
theorem kappa4_tree4_non_traceable_fourteen_vertices {G : SimpleGraph V}
    (hG : G.Connected) (hκ4 : 4 ≤ vertexConnectivity G)
    (hn3 : 3 ≤ Fintype.card V) (htree : TreeLe G 4)
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    6 ≤ G.indepNum ∧ 7 * G.indepNum ≤ 3 * Fintype.card V ∧ 14 ≤ Fintype.card V := by
  have hdc := kappa_tree4_indep_double_count hG (by omega) htree
  obtain ⟨hα_gt, _, _, _, _, _, _⟩ :=
    kappa3_tree4_non_traceable_exact_bounds hG (by omega) hn3 htree hnot
  have h4α : 4 * G.indepNum ≤ 3 * (Fintype.card V - G.indepNum) :=
    (Nat.mul_le_mul_right _ hκ4).trans hdc
  omega

/-- **`R`-anti-edge law from symmetric difference (Module #358).** -/
theorem tree4_no_edge_in_R_of_symdiff_ge_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 : V} (hr1I : r1 ∉ I) (hr2I : r2 ∉ I)
    (hge : 3 ≤ (I.filter (G.Adj r1) \ I.filter (G.Adj r2)).card +
               (I.filter (G.Adj r2) \ I.filter (G.Adj r1)).card) :
    ¬ G.Adj r1 r2 := fun hr12 => by
  have hle := tree4_edge_symdiff_le_two htree hI hr12 hr1I hr2I
  omega

/-- **`R`-anti-edge law for disjoint `I`-neighborhoods (Module #358).** -/
theorem tree4_no_edge_in_R_of_disjoint_nbrs_ge_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 : V} (hr1I : r1 ∉ I) (hr2I : r2 ∉ I)
    (hdisj : Disjoint (I.filter (G.Adj r1)) (I.filter (G.Adj r2)))
    (hge : 3 ≤ (I.filter (G.Adj r1)).card + (I.filter (G.Adj r2)).card) :
    ¬ G.Adj r1 r2 := by
  have h1 : I.filter (G.Adj r1) \ I.filter (G.Adj r2) = I.filter (G.Adj r1) :=
    Finset.sdiff_eq_self_of_disjoint hdisj
  have h2 : I.filter (G.Adj r2) \ I.filter (G.Adj r1) = I.filter (G.Adj r2) :=
    Finset.sdiff_eq_self_of_disjoint hdisj.symm
  exact tree4_no_edge_in_R_of_symdiff_ge_three htree hI hr1I hr2I (by rw [h1, h2]; exact hge)

end ProofGen.Conjecture199.Kappa3Tree4AntiEdge
