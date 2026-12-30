import ProofGen.Conjecture199.Conjecture199Kappa3Tree4Traceable

/-!
# WOWII Conjecture 199 — A.1: Symmetric-Difference Law for `κ ≥ 3, TreeLe G 4` (Module #356)

For ANY independent set `I` in a `TreeLe G 4` graph and ANY edge `r1 ~ r2`
with `r1, r2 ∉ I`, let `N₁ = I.filter (G.Adj r1)` and `N₂ = I.filter (G.Adj r2)`:

1. **`tree4_edge_symdiff_le_two`**:
   **`(N₁ \ N₂).card + (N₂ \ N₁).card ≤ 2`!!**
   (Exact double-star bound `S(1,2)`-freeness applied to `A₁ = N₁ \ N₂`, `A₂ = N₂ \ N₁`!)
2. **`tree4_edge_priv_le_one_of_other_has_priv`**:
   If `r₂` has a private neighbor `y ∈ I` (`G.Adj r₂ y ∧ ¬ G.Adj r₁ y`), then
   **`(N₁ \ N₂).card ≤ 1`** (so `r₁` and `r₂` share at least `N₁.card - 1` neighbors in `I`!)!
3. **`tree4_edge_deg3_shared_eq_two`**:
   If `N₁.card = 3` (the `K_{1,4}` maximum!) and `r₂` has a private neighbor `y ∈ I`,
   then **`(N₁ ∩ N₂).card = 2`**, **`(N₁ \ N₂).card = 1`**, and **`(N₂ \ N₁).card = 1`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4SymDiff

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Nuclear symmetric-difference law for `TreeLe G 4` (Module #356):**
For any independent set `I` and any edge `r1 ~ r2` outside `I`,
`|(N_I(r1) \ N_I(r2))| + |(N_I(r2) \ N_I(r1))| ≤ 2`! -/
theorem tree4_edge_symdiff_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 : V} (hr12 : G.Adj r1 r2)
    (hr1I : r1 ∉ I) (hr2I : r2 ∉ I) :
    (I.filter (G.Adj r1) \ I.filter (G.Adj r2)).card +
    (I.filter (G.Adj r2) \ I.filter (G.Adj r1)).card ≤ 2 := by
  let A1 := I.filter (G.Adj r1) \ I.filter (G.Adj r2)
  let A2 := I.filter (G.Adj r2) \ I.filter (G.Adj r1)
  have hsub1 : A1 ⊆ I := fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hsub2 : A2 ⊆ I := fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hdisj : Disjoint A1 A2 := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hr1_not : r1 ∉ A1 ∪ A2 := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hr1I (hsub1 h1)
    · exact hr1I (hsub2 h2)
  have hr2_not : r2 ∉ A1 ∪ A2 := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hr2I (hsub1 h1)
    · exact hr2I (hsub2 h2)
  have hI_sub : G.IsIndepSet ((A1 ∪ A2 : Finset V) : Set V) := fun x hx y hy hxy ha => by
    have hxI : x ∈ I := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h1 | h2
      · exact hsub1 h1
      · exact hsub2 h2
    have hyI : y ∈ I := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with h1 | h2
      · exact hsub1 h1
      · exact hsub2 h2
    exact hI hxI hyI hxy ha
  exact double_star_priv_le_two_of_tree_le_4 htree hr12 hdisj hr1_not hr2_not hI_sub
    (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2)
    (fun x hx h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hsub1 hx, h⟩))
    (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2)
    (fun x hx h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hsub2 hx, h⟩))

/-- **If `r2` has a private neighbor `y ∈ I`, then `|N_I(r1) \ N_I(r2)| ≤ 1` (Module #356).** -/
theorem tree4_edge_priv_le_one_of_other_has_priv {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 y : V} (hr12 : G.Adj r1 r2)
    (hr1I : r1 ∉ I) (hr2I : r2 ∉ I)
    (hyI : y ∈ I) (hr2y : G.Adj r2 y) (hnr1y : ¬ G.Adj r1 y) :
    (I.filter (G.Adj r1) \ I.filter (G.Adj r2)).card ≤ 1 := by
  have hle := tree4_edge_symdiff_le_two htree hI hr12 hr1I hr2I
  have hy_mem : y ∈ I.filter (G.Adj r2) \ I.filter (G.Adj r1) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyI, hr2y⟩,
      fun h => hnr1y (Finset.mem_filter.mp h).2⟩
  have hpos : 1 ≤ (I.filter (G.Adj r2) \ I.filter (G.Adj r1)).card :=
    Finset.card_pos.mpr ⟨y, hy_mem⟩
  omega

/-- **Exact `|N₁ ∩ N₂| = 2, |N₁ \ N₂| = 1, |N₂ \ N₁| = 1` law when `|N₁| = 3` (Module #356)!** -/
theorem tree4_edge_deg3_shared_eq_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 y : V} (hr12 : G.Adj r1 r2)
    (hr1I : r1 ∉ I) (hr2I : r2 ∉ I)
    (hN1_card : (I.filter (G.Adj r1)).card = 3)
    (hyI : y ∈ I) (hr2y : G.Adj r2 y) (hnr1y : ¬ G.Adj r1 y) :
    (I.filter (G.Adj r1) ∩ I.filter (G.Adj r2)).card = 2 ∧
    (I.filter (G.Adj r1) \ I.filter (G.Adj r2)).card = 1 ∧
    (I.filter (G.Adj r2) \ I.filter (G.Adj r1)).card = 1 := by
  let N1 := I.filter (G.Adj r1)
  let N2 := I.filter (G.Adj r2)
  have hsum := tree4_edge_symdiff_le_two htree hI hr12 hr1I hr2I
  have hy_mem : y ∈ N2 \ N1 :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyI, hr2y⟩,
      fun h => hnr1y (Finset.mem_filter.mp h).2⟩
  have h2_ge1 : 1 ≤ (N2 \ N1).card := Finset.card_pos.mpr ⟨y, hy_mem⟩
  have hN2_le3 : N2.card ≤ 3 :=
    indep_nbrs_le_three_of_tree_le_4 htree (fun h => hr2I (Finset.mem_filter.mp h).1)
      (fun x hx z hz hxz ha => hI (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1 hxz ha)
      (fun x hx => (Finset.mem_filter.mp hx).2)
  have hsplit1 : (N1 ∩ N2).card + (N1 \ N2).card = N1.card :=
    Finset.card_inter_add_card_sdiff N1 N2
  have hsplit2 : (N2 ∩ N1).card + (N2 \ N1).card = N2.card :=
    Finset.card_inter_add_card_sdiff N2 N1
  rw [Finset.inter_comm] at hsplit2
  change (N1 ∩ N2).card = 2 ∧ (N1 \ N2).card = 1 ∧ (N2 \ N1).card = 1
  change (N1 \ N2).card + (N2 \ N1).card ≤ 2 at hsum
  change N1.card = 3 at hN1_card
  omega

end ProofGen.Conjecture199.Kappa3Tree4SymDiff
