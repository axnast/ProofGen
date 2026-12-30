import ProofGen.Conjecture199.Conjecture199Kappa2Tree4MaxIndep

/-!
# WOWII Conjecture 199 — A.1: `κ = 2, tree(G) ≤ 4` Non-Adjacent Cover & Degree-3 Clique Law (Module #259)

Sharp consequences of **Module #258** (`adj_of_common_and_priv_indep_nbrs`,
`max_indep_compl_nbr_bounds`) for any maximum independent set `I` under
`TreeLe G 4` (zero `sorry`, zero custom axioms, 0 warnings):

1. **`nbr_subset_or_subset_of_nonadj_common`**:
   For any non-adjacent `r1, r2 ∉ I` (`r1 ≠ r2`) sharing a neighbor `c ∈ I`,
   either `N_I(r1) ⊆ N_I(r2)` or `N_I(r2) ⊆ N_I(r1)`.
2. **`union_nbrs_le_three_of_nonadj_common`**:
   For any non-adjacent `r1, r2 ∉ I` (`r1 ≠ r2`) sharing a neighbor `c ∈ I`,
   `|(N_I(r1) ∪ N_I(r2))| ≤ 3`.
3. **`exists_common_miss_of_indep4_nonadj_common`**:
   When `I.card = 4`, any non-adjacent `r1, r2 ∉ I` sharing a neighbor in `I`
   both miss a common vertex `x ∈ I`.
4. **`adj_of_deg3_ne_nbrs_indep4`**:
   **Degree-3 Clique Law:** When `I.card = 4`, any two vertices `r1, r2 ∉ I`
   with `|N_I(r1)| = 3`, `|N_I(r2)| = 3`, and `N_I(r1) ≠ N_I(r2)` MUST be
   adjacent (`G.Adj r1 r2`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4NbrCover

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4MaxIndep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For non-adjacent `r1, r2 ∉ I` (`r1 ≠ r2`) sharing a neighbor `c ∈ I`,
their `I`-neighborhoods are comparable by inclusion. -/
theorem nbr_subset_or_subset_of_nonadj_common {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 c : V} (hr12 : r1 ≠ r2) (hn12 : ¬ G.Adj r1 r2)
    (hr1 : r1 ∉ I) (hr2 : r2 ∉ I)
    (hc : c ∈ I) (hr1c : G.Adj r1 c) (hr2c : G.Adj r2 c) :
    (∀ x ∈ I, G.Adj r1 x → G.Adj r2 x) ∨
    (∀ x ∈ I, G.Adj r2 x → G.Adj r1 x) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨a, ha, hr1a, hn2a⟩, ⟨b, hb, hr2b, hn1b⟩⟩ := hnot
  exact hn12 (adj_of_common_and_priv_indep_nbrs htree hI hr12 hr1 hr2
    ha hb hc hr1a hr1c hn1b hr2c hr2b hn2a)

/-- For non-adjacent `r1, r2 ∉ I` (`r1 ≠ r2`) sharing a neighbor `c ∈ I`,
their combined `I`-neighborhood has size at most `3`. -/
theorem union_nbrs_le_three_of_nonadj_common {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hmaxI : I.card = G.indepNum)
    {r1 r2 c : V} (hr12 : r1 ≠ r2) (hn12 : ¬ G.Adj r1 r2)
    (hr1 : r1 ∉ I) (hr2 : r2 ∉ I)
    (hc : c ∈ I) (hr1c : G.Adj r1 c) (hr2c : G.Adj r2 c) :
    open Classical in
    (I.filter (fun x => G.Adj r1 x ∨ G.Adj r2 x)).card ≤ 3 := by
  classical
  rcases nbr_subset_or_subset_of_nonadj_common htree hI hr12 hn12 hr1 hr2 hc hr1c hr2c with h12 | h21
  · have hsub : I.filter (fun x => G.Adj r1 x ∨ G.Adj r2 x) ⊆ I.filter (G.Adj r2) := fun x hx => by
      have hxI := (Finset.mem_filter.mp hx).1
      rcases (Finset.mem_filter.mp hx).2 with h1 | h2
      · exact Finset.mem_filter.mpr ⟨hxI, h12 x hxI h1⟩
      · exact Finset.mem_filter.mpr ⟨hxI, h2⟩
    exact (Finset.card_le_card hsub).trans (max_indep_compl_nbr_bounds htree hI hmaxI hr2).2
  · have hsub : I.filter (fun x => G.Adj r1 x ∨ G.Adj r2 x) ⊆ I.filter (G.Adj r1) := fun x hx => by
      have hxI := (Finset.mem_filter.mp hx).1
      rcases (Finset.mem_filter.mp hx).2 with h1 | h2
      · exact Finset.mem_filter.mpr ⟨hxI, h1⟩
      · exact Finset.mem_filter.mpr ⟨hxI, h21 x hxI h2⟩
    exact (Finset.card_le_card hsub).trans (max_indep_compl_nbr_bounds htree hI hmaxI hr1).2

/-- When `I.card = 4`, any two non-adjacent vertices `r1, r2 ∉ I` sharing a
neighbor in `I` both miss a common vertex `x ∈ I`. -/
theorem exists_common_miss_of_indep4_nonadj_common {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI4 : I.card = 4) (hmaxI : I.card = G.indepNum)
    {r1 r2 c : V} (hr12 : r1 ≠ r2) (hn12 : ¬ G.Adj r1 r2)
    (hr1 : r1 ∉ I) (hr2 : r2 ∉ I)
    (hc : c ∈ I) (hr1c : G.Adj r1 c) (hr2c : G.Adj r2 c) :
    ∃ x ∈ I, ¬ G.Adj r1 x ∧ ¬ G.Adj r2 x := by
  classical
  have hle := union_nbrs_le_three_of_nonadj_common htree hI hmaxI hr12 hn12 hr1 hr2 hc hr1c hr2c
  have hlt : (I.filter (fun x => G.Adj r1 x ∨ G.Adj r2 x)).card < I.card := by omega
  obtain ⟨x, hxI, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x, hxI, ?_, ?_⟩
  · intro h1; exact hx_not (Finset.mem_filter.mpr ⟨hxI, Or.inl h1⟩)
  · intro h2; exact hx_not (Finset.mem_filter.mpr ⟨hxI, Or.inr h2⟩)

/-- **Degree-3 Clique Law (Module #259):**
When `I.card = 4` is a maximum independent set under `TreeLe G 4`, any two
vertices `r1, r2 ∉ I` with `|N_I(r1)| = 3`, `|N_I(r2)| = 3`, and distinct
`I`-neighborhoods (`N_I(r1) ≠ N_I(r2)`) must be adjacent (`G.Adj r1 r2`)! -/
theorem adj_of_deg3_ne_nbrs_indep4 {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI4 : I.card = 4)
    {r1 r2 : V} (hr1 : r1 ∉ I) (hr2 : r2 ∉ I)
    (hdeg1 : open Classical in (I.filter (G.Adj r1)).card = 3)
    (hdeg2 : open Classical in (I.filter (G.Adj r2)).card = 3)
    (hne_nbrs : ∃ x ∈ I, (G.Adj r1 x ∧ ¬ G.Adj r2 x) ∨ (G.Adj r2 x ∧ ¬ G.Adj r1 x)) :
    G.Adj r1 r2 := by
  classical
  have hr12 : r1 ≠ r2 := by
    rintro rfl
    obtain ⟨x, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hne_nbrs <;> exact h2 h1
  -- Extract private neighbors `a` (for `r1`) and `b` (for `r2`) using `|N_I(r1)| = |N_I(r2)| = 3`.
  have hpriv1 : ∃ a ∈ I, G.Adj r1 a ∧ ¬ G.Adj r2 a := by
    by_contra hall; push Not at hall
    have hsub : I.filter (G.Adj r1) ⊆ I.filter (G.Adj r2) := fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        hall x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨x, hxI, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ := hne_nbrs
    · exact h2 (hall x hxI h1)
    · have : x ∈ I.filter (G.Adj r1) := heq ▸ Finset.mem_filter.mpr ⟨hxI, h2⟩
      exact h1 (Finset.mem_filter.mp this).2
  have hpriv2 : ∃ b ∈ I, G.Adj r2 b ∧ ¬ G.Adj r1 b := by
    by_contra hall; push Not at hall
    have hsub : I.filter (G.Adj r2) ⊆ I.filter (G.Adj r1) := fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        hall x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨a, haI, h1a, h2a⟩ := hpriv1
    have : a ∈ I.filter (G.Adj r2) := heq.symm ▸ Finset.mem_filter.mpr ⟨haI, h1a⟩
    exact h2a (Finset.mem_filter.mp this).2
  obtain ⟨a, haI, hr1a, hn2a⟩ := hpriv1
  obtain ⟨b, hbI, hr2b, hn1b⟩ := hpriv2
  -- By pigeonhole (`3 + 3 > 4`), `N_I(r1)` and `N_I(r2)` share a common vertex `c ∈ I`.
  have hcommon : ∃ c ∈ I, G.Adj r1 c ∧ G.Adj r2 c := by
    by_contra hall; push Not at hall
    have hdisj : Disjoint (I.filter (G.Adj r1)) (I.filter (G.Adj r2)) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        hall x (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hle := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset (G.Adj r1) I) (Finset.filter_subset (G.Adj r2) I))
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  obtain ⟨c, hcI, hr1c, hr2c⟩ := hcommon
  exact adj_of_common_and_priv_indep_nbrs htree hI hr12 hr1 hr2
    haI hbI hcI hr1a hr1c hn1b hr2c hr2b hn2a

end ProofGen.Conjecture199.Kappa2Tree4NbrCover
