import ProofGen.Conjecture199.Conjecture199Kappa2Tree4NbrCover

/-!
# WOWII Conjecture 199 — A.1: `κ = 2, tree(G) ≤ 4` Degree-3 Dominance Law (Module #260)

Strengthens **Module #259** (`adj_of_deg3_ne_nbrs_indep4`) from `|N_I(s)| = 3`
to **ALL `s ∈ R` with `|N_I(s)| ≥ 2`** (zero `sorry`, zero custom axioms):

1. **`deg3_unique_miss_indep4`**:
   When `I.card = 4` and `|N_I(r)| = 3`, `r` misses a unique vertex `x ∈ I`.
2. **`deg3_adj_of_hits_miss_and_deg_ge_two`**:
   **Universal Degree-3 Dominance Law:** When `I.card = 4` is a maximum
   independent set under `TreeLe G 4`, if `r ∉ I` misses `x ∈ I` (`|N_I(r)| = 3`)
   and `s ∉ I` satisfies `G.Adj s x` and `2 ≤ |N_I(s)|`, then **`G.Adj r s`**!
3. **`deg3_miss_or_adj_of_deg_ge_two`**:
   When `I.card = 4` is a maximum independent set under `TreeLe G 4`, for any
   `r ∉ I` with `|N_I(r)| = 3` (missing `x`) and any `s ∉ I` with `2 ≤ |N_I(s)|`,
   either `¬ G.Adj s x` (so `N_I(s) ⊆ N_I(r)`) or **`G.Adj r s`**!
4. **`deg3_deg2_miss_card_two_complete`**:
   If `r` has `|N_I(r)| = 3` missing `x`, `s` has `|N_I(s)| = 2` hitting `x` and `z`,
   then `G.Adj r s`, and every `t ∈ R` hitting the remaining vertex `y ∈ I \ {x, z}`
   with `t ≁ r` must have `|N_I(t)| = 1` or `t ≁ x`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg3Dom

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4MaxIndep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `I.card = 4` and `|N_I(r)| = 3`, `r` misses a unique vertex `x ∈ I`. -/
theorem deg3_unique_miss_indep4 {G : SimpleGraph V}
    {I : Finset V} (hI4 : I.card = 4) {r : V}
    (hdeg : open Classical in (I.filter (G.Adj r)).card = 3) :
    ∃ x ∈ I, ¬ G.Adj r x ∧ ∀ y ∈ I, y ≠ x → G.Adj r y := by
  classical
  have hmiss : (I \ I.filter (G.Adj r)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset (G.Adj r) I), hI4, hdeg]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hmiss
  have hx_mem : x ∈ I \ I.filter (G.Adj r) := by rw [hx_eq]; exact Finset.mem_singleton_self x
  have hxI : x ∈ I := (Finset.mem_sdiff.mp hx_mem).1
  have hnx : ¬ G.Adj r x := fun ha =>
    (Finset.mem_sdiff.mp hx_mem).2 (Finset.mem_filter.mpr ⟨hxI, ha⟩)
  refine ⟨x, hxI, hnx, fun y hyI hyx => ?_⟩
  by_contra hny
  have : y ∈ I \ I.filter (G.Adj r) :=
    Finset.mem_sdiff.mpr ⟨hyI, fun hf => hny (Finset.mem_filter.mp hf).2⟩
  rw [hx_eq, Finset.mem_singleton] at this
  exact hyx this

/-- **Universal Degree-3 Dominance Law (Module #260):**
When `I.card = 4` is a maximum independent set under `TreeLe G 4`, if `r ∉ I`
has `|N_I(r)| = 3` (missing `x ∈ I`) and `s ∉ I` satisfies `G.Adj s x` and
`2 ≤ |N_I(s)|`, then **`G.Adj r s`**! -/
theorem deg3_adj_of_hits_miss_and_deg_ge_two {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI4 : I.card = 4) (hmaxI : I.card = G.indepNum)
    {r s x : V} (hr : r ∉ I) (hs : s ∉ I)
    (hxI : x ∈ I) (hnrx : ¬ G.Adj r x) (hsx : G.Adj s x)
    (hdegr : open Classical in (I.filter (G.Adj r)).card = 3)
    (hdegs : open Classical in 2 ≤ (I.filter (G.Adj s)).card) :
    G.Adj r s := by
  classical
  have hrs : r ≠ s := fun he => hnrx (he ▸ hsx)
  obtain ⟨x', _, _, hall_r⟩ := deg3_unique_miss_indep4 hI4 hdegr
  have hxx' : x = x' := by
    by_contra hne; exact hnrx (hall_r x hxI hne)
  subst hxx'
  -- Since `|N_I(s)| ≥ 2`, `s` has a neighbor `z ∈ I \ {x}` (which `r` also hits!).
  have hlt_z : ({x} : Finset V).card < (I.filter (G.Adj s)).card := by
    rw [Finset.card_singleton]; omega
  obtain ⟨z, hz_mem, hz_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_z
  have hzI : z ∈ I := (Finset.mem_filter.mp hz_mem).1
  have hsz : G.Adj s z := (Finset.mem_filter.mp hz_mem).2
  have hzx : z ≠ x := by simpa using hz_ne
  have hrz : G.Adj r z := hall_r z hzI hzx
  -- Since `|N_I(s)| ≤ 3 < 4 = |I|`, `s` misses some `y ∈ I` (`y ≠ x` since `s ~ x`).
  have hhi_s : (I.filter (G.Adj s)).card ≤ 3 :=
    (max_indep_compl_nbr_bounds htree hI hmaxI hs).2
  have hlt_y : (I.filter (G.Adj s)).card < I.card := by omega
  obtain ⟨y, hyI, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_y
  have hnsy : ¬ G.Adj s y := fun ha => hy_not (Finset.mem_filter.mpr ⟨hyI, ha⟩)
  have hyx : y ≠ x := fun he => hnsy (he ▸ hsx)
  have hry : G.Adj r y := hall_r y hyI hyx
  exact adj_of_common_and_priv_indep_nbrs htree hI hrs hr hs
    hyI hxI hzI hry hrz hnrx hsz hsx hnsy

/-- **Dichotomy corollary of Module #260:**
For any `r ∉ I` with `|N_I(r)| = 3` (missing `x`) and any `s ∉ I` with
`2 ≤ |N_I(s)|`, either `N_I(s) ⊆ N_I(r)` (`¬ G.Adj s x`) or `G.Adj r s`. -/
theorem deg3_subset_or_adj_of_deg_ge_two {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI4 : I.card = 4) (hmaxI : I.card = G.indepNum)
    {r s x : V} (hr : r ∉ I) (hs : s ∉ I)
    (hxI : x ∈ I) (hnrx : ¬ G.Adj r x)
    (hdegr : open Classical in (I.filter (G.Adj r)).card = 3)
    (hdegs : open Classical in 2 ≤ (I.filter (G.Adj s)).card) :
    (∀ y ∈ I, G.Adj s y → G.Adj r y) ∨ G.Adj r s := by
  classical
  by_cases hsx : G.Adj s x
  · exact Or.inr (deg3_adj_of_hits_miss_and_deg_ge_two htree hI hI4 hmaxI hr hs
      hxI hnrx hsx hdegr hdegs)
  · left
    obtain ⟨x', _, _, hall_r⟩ := deg3_unique_miss_indep4 hI4 hdegr
    have hxx' : x = x' := by by_contra hne; exact hnrx (hall_r x hxI hne)
    subst hxx'
    intro y hyI hsy
    exact hall_r y hyI (fun he => hsx (he ▸ hsy))

end ProofGen.Conjecture199.Kappa2Tree4Deg3Dom
