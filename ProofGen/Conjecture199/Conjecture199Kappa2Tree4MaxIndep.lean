import ProofGen.Conjecture199.Conjecture199Kappa2Tree4R3

/-!
# WOWII Conjecture 199 — A.1: `κ = 2, tree(G) ≤ 4` Maximum Independent Set Structure (Module #258)

For any `2`-connected graph `G` with `TreeLe G 4`, a maximum independent set
`I` (`I.card = G.indepNum`), and `R = Finset.univ \ I`, proves four sharp
unconditional structural laws (zero `sorry`, zero custom axioms):

1. **`max_indep_compl_nbr_bounds`**:
   Every `r ∈ R` satisfies `1 ≤ (I.filter (G.Adj r)).card ∧ (I.filter (G.Adj r)).card ≤ 3`
   (maximality of `I` gives `≥ 1`; `K₁,₄`-freeness #253 gives `≤ 3`).
2. **`adj_of_common_and_priv_indep_nbrs`**:
   If `r1, r2 ∈ R` share a neighbor `c ∈ I` and each has a private neighbor in `I`
   (`a ∈ N_I(r1) \ N_I(r2)`, `b ∈ N_I(r2) \ N_I(r1)`), then **`G.Adj r1 r2`**
   (else `a - r1 - c - r2 - b` is an induced `P₅`, contradicting #253).
3. **`priv_diff_sum_le_two_of_adj`**:
   For ANY adjacent pair `r1 ~ r2` in `R`:
     `(I.filter (fun x => G.Adj r1 x ∧ ¬ G.Adj r2 x)).card +
      (I.filter (fun x => G.Adj r2 x ∧ ¬ G.Adj r1 x)).card ≤ 2`
   (direct `double_star_priv_le_two_of_tree_le_4` #253).
4. **`nbr_subset_of_adj_and_two_priv`**:
   If `r1, r2 ∈ R` are adjacent and `r1` has `≥ 2` neighbors in `I` missed by `r2`,
   then **`∀ x ∈ I, G.Adj r2 x → G.Adj r1 x`** (`N_I(r2) ⊆ N_I(r1)`!).
5. **`nbr_subset_of_adj_deg_one`**:
   If `r1, r2 ∈ R` are adjacent and `|N_I(r1)| = 1` with `N_I(r1) = {a}` and
   `¬ G.Adj r2 a`, then **`|N_I(r2)| = 1`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4MaxIndep

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex `r ∉ I` of a maximum independent set `I` under `TreeLe G 4`
has between `1` and `3` neighbors in `I`. -/
theorem max_indep_compl_nbr_bounds {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hmaxI : I.card = G.indepNum)
    {r : V} (hr : r ∉ I) :
    1 ≤ (I.filter (G.Adj r)).card ∧ (I.filter (G.Adj r)).card ≤ 3 := by
  classical
  have hlo : 1 ≤ (I.filter (G.Adj r)).card := by
    by_contra h0
    have hempty : I.filter (G.Adj r) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hno : ∀ x ∈ I, ¬ G.Adj r x := fun x hx ha => by
      have : x ∈ I.filter (G.Adj r) := Finset.mem_filter.mpr ⟨hx, ha⟩
      simp [hempty] at this
    have hindep' : G.IsIndepSet ((insert r I : Finset V) : Set V) := by
      intro x hx y hy hxy ha
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
      · exact hxy rfl
      · exact hno y hyI ha
      · exact hno x hxI ha.symm
      · exact hI hxI hyI hxy ha
    have hle : (insert r I).card ≤ G.indepNum :=
      IsIndepSet.card_le_indepNum hindep'
    rw [Finset.card_insert_of_notMem hr, hmaxI] at hle
    omega
  have hhi : (I.filter (G.Adj r)).card ≤ 3 := by
    have hsub_indep : G.IsIndepSet ((I.filter (G.Adj r) : Finset V) : Set V) :=
      hI.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
    have hr_not : r ∉ I.filter (G.Adj r) := fun hm => hr (Finset.mem_filter.mp hm).1
    exact indep_nbrs_le_three_of_tree_le_4 htree hr_not hsub_indep
      (fun a ha => (Finset.mem_filter.mp ha).2)
  exact ⟨hlo, hhi⟩

/-- If `r1, r2 ∉ I` (`r1 ≠ r2`) share a neighbor `c ∈ I` and have private
neighbors `a, b ∈ I` (`r1 ~ a, r1 ≁ b`, `r2 ~ b, r2 ≁ a`), then `TreeLe G 4`
forces **`G.Adj r1 r2`** (else `a - r1 - c - r2 - b` is an induced `P₅`). -/
theorem adj_of_common_and_priv_indep_nbrs {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 a b c : V}
    (hr12 : r1 ≠ r2) (hr1 : r1 ∉ I) (hr2 : r2 ∉ I)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (hr1a : G.Adj r1 a) (hr1c : G.Adj r1 c) (hn1b : ¬ G.Adj r1 b)
    (hr2c : G.Adj r2 c) (hr2b : G.Adj r2 b) (hn2a : ¬ G.Adj r2 a) :
    G.Adj r1 r2 := by
  by_contra hn12
  have hab : a ≠ b := fun h => hn1b (h ▸ hr1a)
  have hac : a ≠ c := fun h => hn2a (h ▸ hr2c)
  have hbc : b ≠ c := fun h => hn1b (h ▸ hr1c)
  have hnd : ([a, r1, c, r2, b] : List V).Nodup := by
    simp [hac, hab, hbc.symm, hr12,
          show a ≠ r1 from fun h => hr1 (h ▸ ha),
          show a ≠ r2 from fun h => hr2 (h ▸ ha),
          show r1 ≠ c from fun h => hr1 (h ▸ hc),
          show r1 ≠ b from fun h => hr1 (h ▸ hb),
          show c ≠ r2 from fun h => hr2 (h ▸ hc),
          show r2 ≠ b from fun h => hr2 (h ▸ hb)]
  exact no_nonadj_p5_in_indep_of_tree_le_4 htree
    (hI ha hb hab) (hI ha hc hac) (hI hb hc hbc)
    hn12 hr1a hr1c hn1b hr2c hr2b hn2a hnd

/-- **Symmetric-difference bound for adjacent vertices in `R = V \ I` (Module #258):**
For any adjacent pair `r1 ~ r2` outside an independent set `I`, the sum of
their private `I`-neighbor counts is at most `2`. -/
theorem priv_diff_sum_le_two_of_adj {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 : V} (hr12 : G.Adj r1 r2)
    (hr1 : r1 ∉ I) (hr2 : r2 ∉ I) :
    (I.filter (fun x => G.Adj r1 x ∧ ¬ G.Adj r2 x)).card +
    (I.filter (fun x => G.Adj r2 x ∧ ¬ G.Adj r1 x)).card ≤ 2 := by
  classical
  let A1 := I.filter (fun x => G.Adj r1 x ∧ ¬ G.Adj r2 x)
  let A2 := I.filter (fun x => G.Adj r2 x ∧ ¬ G.Adj r1 x)
  have hdisj : Disjoint A1 A2 := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
  have hr1_not : r1 ∉ A1 ∪ A2 := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hr1 (Finset.mem_filter.mp h1).1
    · exact hr1 (Finset.mem_filter.mp h2).1
  have hr2_not : r2 ∉ A1 ∪ A2 := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hr2 (Finset.mem_filter.mp h1).1
    · exact hr2 (Finset.mem_filter.mp h2).1
  have hsubI : G.IsIndepSet ((A1 ∪ A2 : Finset V) : Set V) :=
    hI.mono fun x hx => by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
  exact double_star_priv_le_two_of_tree_le_4 htree hr12 hdisj hr1_not hr2_not hsubI
    (fun a ha => (Finset.mem_filter.mp ha).2.1)
    (fun a ha => (Finset.mem_filter.mp ha).2.2)
    (fun a ha => (Finset.mem_filter.mp ha).2.1)
    (fun a ha => (Finset.mem_filter.mp ha).2.2)

/-- If `r1 ~ r2` outside `I` and `r1` has `≥ 2` neighbors in `I` missed by `r2`,
then `N_I(r2) ⊆ N_I(r1)`! -/
theorem nbr_subset_of_adj_and_two_priv {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 : V} (hr12 : G.Adj r1 r2)
    (hr1 : r1 ∉ I) (hr2 : r2 ∉ I)
    (h2 : 2 ≤ (I.filter (fun x => G.Adj r1 x ∧ ¬ G.Adj r2 x)).card) :
    ∀ x ∈ I, G.Adj r2 x → G.Adj r1 x := by
  classical
  have hsum := priv_diff_sum_le_two_of_adj htree hI hr12 hr1 hr2
  have h0 : (I.filter (fun x => G.Adj r2 x ∧ ¬ G.Adj r1 x)).card = 0 := by omega
  have hemp := Finset.card_eq_zero.mp h0
  intro x hx h2x
  by_contra h1x
  have : x ∈ I.filter (fun y => G.Adj r2 y ∧ ¬ G.Adj r1 y) :=
    Finset.mem_filter.mpr ⟨hx, h2x, h1x⟩
  simp [hemp] at this

/-- If `r1 ~ r2` outside a maximum independent set `I`, `|N_I(r1)| = 1` with
`N_I(r1) = {a}`, and `¬ G.Adj r2 a`, then **`|N_I(r2)| = 1`**! -/
theorem nbr_card_one_of_adj_deg_one {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hmaxI : I.card = G.indepNum)
    {r1 r2 a : V} (hr12 : G.Adj r1 r2)
    (hr1 : r1 ∉ I) (hr2 : r2 ∉ I)
    (ha : a ∈ I) (hr1a : G.Adj r1 a) (hn2a : ¬ G.Adj r2 a)
    (huniq1 : ∀ x ∈ I, G.Adj r1 x → x = a) :
    (I.filter (G.Adj r2)).card = 1 := by
  classical
  have hlo := (max_indep_compl_nbr_bounds htree hI hmaxI hr2).1
  have hsum := priv_diff_sum_le_two_of_adj htree hI hr12 hr1 hr2
  have ha_in : a ∈ I.filter (fun x => G.Adj r1 x ∧ ¬ G.Adj r2 x) :=
    Finset.mem_filter.mpr ⟨ha, hr1a, hn2a⟩
  have h1_ge : 1 ≤ (I.filter (fun x => G.Adj r1 x ∧ ¬ G.Adj r2 x)).card :=
    Finset.card_pos.mpr ⟨a, ha_in⟩
  have hsub : I.filter (G.Adj r2) ⊆ I.filter (fun x => G.Adj r2 x ∧ ¬ G.Adj r1 x) :=
    fun x hx => by
      have hxI := (Finset.mem_filter.mp hx).1
      have h2x := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨hxI, h2x, fun h1x => hn2a (huniq1 x hxI h1x ▸ h2x)⟩
  have hle := Finset.card_le_card hsub
  omega

end ProofGen.Conjecture199.Kappa2Tree4MaxIndep
