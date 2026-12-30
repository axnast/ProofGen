import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2K

/-!
# WOWII Conjecture 199 — Tight-Case `(Gap-Ex1')` `R₀`–`R₁` Boundary Bound (Module #22)

Formalizes the exact boundary theorem governing the residual non-adjacent disjoint
`(r₀, r₁)` subcase of corrected **`(Gap-Ex1')`** (`TreeLe G (κ + 2)`, `I` independent):

Let `r₀ ∉ I` have `X = N_I(r₀)` of size `|X| = κ + 1`. Define:
- `u ∈ R₀` if `u` is adjacent to `r₀` or shares a neighbor in `X` with `r₀`.
- `v ∈ R₁` if `v` is NOT adjacent to `r₀` and has `N_I(v) ∩ X = ∅`.

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`r0_balance_bound`:** Every `u ∈ R₀ \ {r₀}` satisfies
   `|N_I(u) \ X| + 1 ≤ |N_I(u) ∩ X|`.
2. **`r0_outside_le_half`:** If `|N_I(u)| ≤ κ + 1`, then `2 * |N_I(u) \ X| ≤ κ`
   (i.e. `|N_I(u) \ X| ≤ κ / 2`).
3. **`r0_r1_boundary_deg_le`:** Every `v ∈ R₁` that is **either adjacent to some
   `u ∈ R₀ \ {r₀}` OR shares a neighbor in `I` with some `u ∈ R₀ \ {r₀}`** satisfies
   **`|N_I(v)| + 1 ≤ κ`**!
   (This generalizes `dY_cancellation_lemma` from shared-neighbor crossings to
   **all** crossings including direct `R`-edges!)
4. **`r1_high_deg_isolated_from_r0`:** Contrapositive — any `v ∈ R₁` with
   `κ ≤ |N_I(v)|` has **no edges to `R₀`** and **no shared `I`-neighbors with `R₀`**.

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.GapEx1PrimeR0

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 1 (`R₀` Balance Bound):**
If `u ∉ I` (`u ≠ r₀`) is adjacent to `r₀` or shares a neighbor in `X = N_I(r₀)`
(`|X| = κ + 1`) with `r₀`, then under `TreeLe G (κ + 2)`:
`|(N_I(u) \ X)| + 1 ≤ |(N_I(u) ∩ X)|`. -/
theorem r0_balance_bound {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {I X : Finset V} (hI_indep : G.IsIndepSet (I : Set V))
    (hXI : X ⊆ I) (hX_card : X.card = κ + 1)
    {r₀ u : V} (hr0_notI : r₀ ∉ I) (hu_notI : u ∉ I) (hne : r₀ ≠ u)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_all : ∀ i ∈ I, G.Adj r₀ i → i ∈ X)
    (hlink : G.Adj r₀ u ∨ ∃ x ∈ X, G.Adj u x) :
    ((I.filter (fun i => G.Adj u i)) \ X).card + 1 ≤
    ((I.filter (fun i => G.Adj u i)) ∩ X).card := by
  let Nu : Finset V := I.filter (fun i => G.Adj u i)
  let A₁ := X \ Nu
  let B₁ := Nu \ X
  have hdisj : Disjoint A₁ B₁ := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_sdiff.mp hvA).1
  have hsub : A₁ ∪ B₁ ⊆ I := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact hXI (Finset.mem_sdiff.mp h).1
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
  have hsym : A₁.card + B₁.card ≤ κ := by
    refine symdiff_le_kappa_of_adj_or_share htree hne ?_ hdisj
      (fun h => hr0_notI (hsub h)) (fun h => hu_notI (hsub h))
      (hI_indep.mono (by exact_mod_cast hsub))
      (fun a ha => hX_adj a (Finset.mem_sdiff.mp ha).1)
      (fun a ha h => (Finset.mem_sdiff.mp ha).2
        (Finset.mem_filter.mpr ⟨hXI (Finset.mem_sdiff.mp ha).1, h⟩))
      (fun b hb => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2)
      (fun b hb h => (Finset.mem_sdiff.mp hb).2
        (hX_all b (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1 h))
    rcases hlink with hadj | ⟨x, hxX, hux⟩
    · exact Or.inl hadj
    · refine Or.inr ⟨x, ?_, hX_adj x hxX, hux,
        hI_indep.mono (by exact_mod_cast Finset.insert_subset (hXI hxX) hsub)⟩
      intro h
      rcases Finset.mem_union.mp h with hA | hB
      · exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_filter.mpr ⟨hXI hxX, hux⟩)
      · exact (Finset.mem_sdiff.mp hB).2 hxX
  have hsplit : A₁.card + (Nu ∩ X).card = X.card := by
    have := Finset.card_sdiff_add_card_inter X Nu
    rwa [Finset.inter_comm X Nu] at this
  change B₁.card + 1 ≤ (Nu ∩ X).card
  omega

/-- **Lemma 2 (`R₀` Outside-Degree Bound):**
Combining `r0_balance_bound` with the star bound `|N_I(u)| ≤ κ + 1` gives
`2 * |N_I(u) \ X| ≤ κ` (i.e. `|N_I(u) \ X| ≤ κ / 2`). -/
theorem r0_outside_le_half {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {I X : Finset V} (hI_indep : G.IsIndepSet (I : Set V))
    (hXI : X ⊆ I) (hX_card : X.card = κ + 1)
    {r₀ u : V} (hr0_notI : r₀ ∉ I) (hu_notI : u ∉ I) (hne : r₀ ≠ u)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_all : ∀ i ∈ I, G.Adj r₀ i → i ∈ X)
    (hlink : G.Adj r₀ u ∨ ∃ x ∈ X, G.Adj u x) :
    2 * ((I.filter (fun i => G.Adj u i)) \ X).card ≤ κ := by
  let Nu : Finset V := I.filter (fun i => G.Adj u i)
  have hbal := r0_balance_bound htree hI_indep hXI hX_card hr0_notI hu_notI hne hX_adj hX_all hlink
  have hstar : Nu.card + 1 ≤ κ + 2 :=
    card_indep_nbrs_le_of_tree_le htree
      (fun h => hu_notI ((Finset.filter_subset _ I) h))
      (hI_indep.mono (by exact_mod_cast Finset.filter_subset _ I))
      (fun a ha => (Finset.mem_filter.mp ha).2)
  have hsplit : (Nu \ X).card + (Nu ∩ X).card = Nu.card :=
    Finset.card_sdiff_add_card_inter Nu X
  change (Nu \ X).card + 1 ≤ (Nu ∩ X).card at hbal
  change 2 * (Nu \ X).card ≤ κ
  omega

/-- **Lemma 3 (`R₀`–`R₁` Boundary Degree Bound):**
If `u ∈ R₀ \ {r₀}` and `v ∉ I` (`u ≠ v`) has `N_I(v) ∩ X = ∅` and either
`G.Adj u v` OR `u` and `v` share a neighbor in `I`, then **`|N_I(v)| + 1 ≤ κ`**! -/
theorem r0_r1_boundary_deg_le {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {I X : Finset V} (hI_indep : G.IsIndepSet (I : Set V))
    (hXI : X ⊆ I) (hX_card : X.card = κ + 1)
    {r₀ u v : V} (hr0_notI : r₀ ∉ I) (hu_notI : u ∉ I) (hv_notI : v ∉ I)
    (hr0u : r₀ ≠ u) (huv : u ≠ v)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_all : ∀ i ∈ I, G.Adj r₀ i → i ∈ X)
    (hu_in_R0 : G.Adj r₀ u ∨ ∃ x ∈ X, G.Adj u x)
    (hv_no_X : ∀ x ∈ X, ¬ G.Adj v x)
    (hcross : G.Adj u v ∨ ∃ y ∈ I, G.Adj u y ∧ G.Adj v y) :
    (I.filter (fun i => G.Adj v i)).card + 1 ≤ κ := by
  let Nu : Finset V := I.filter (fun i => G.Adj u i)
  let Nv : Finset V := I.filter (fun i => G.Adj v i)
  have hbal : (Nu \ X).card + 1 ≤ (Nu ∩ X).card :=
    r0_balance_bound htree hI_indep hXI hX_card hr0_notI hu_notI hr0u hX_adj hX_all hu_in_R0
  have hdisj_XN : Disjoint X Nv := by
    rw [Finset.disjoint_left]
    intro x hxX hxNv
    exact hv_no_X x hxX (Finset.mem_filter.mp hxNv).2
  -- Compare `u` and `v` on `Nu \ Nv` and `Nv \ Nu`.
  let A₂ := Nu \ Nv
  let B₂ := Nv \ Nu
  have hdisj2 : Disjoint A₂ B₂ := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    exact (Finset.mem_sdiff.mp hwB).2 (Finset.mem_sdiff.mp hwA).1
  have hsub2 : A₂ ∪ B₂ ⊆ I := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
  have hsym2 : A₂.card + B₂.card ≤ κ := by
    refine symdiff_le_kappa_of_adj_or_share htree huv ?_ hdisj2
      (fun h => hu_notI (hsub2 h)) (fun h => hv_notI (hsub2 h))
      (hI_indep.mono (by exact_mod_cast hsub2))
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2)
      (fun a ha h => (Finset.mem_sdiff.mp ha).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1, h⟩))
      (fun b hb => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2)
      (fun b hb h => (Finset.mem_sdiff.mp hb).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1, h⟩))
    rcases hcross with hadj | ⟨y, hyI, huy, hvy⟩
    · exact Or.inl hadj
    · refine Or.inr ⟨y, ?_, huy, hvy,
        hI_indep.mono (by exact_mod_cast Finset.insert_subset hyI hsub2)⟩
      intro h
      rcases Finset.mem_union.mp h with hA | hB
      · exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_filter.mpr ⟨hyI, hvy⟩)
      · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨hyI, huy⟩)
  have h1_sub : (Nu ∩ X).card ≤ A₂.card := by
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).1,
      Finset.disjoint_left.mp hdisj_XN (Finset.mem_inter.mp hw).2⟩
  have h2_sub : (Nv ∩ Nu).card ≤ (Nu \ X).card := by
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2,
      Finset.disjoint_right.mp hdisj_XN (Finset.mem_inter.mp hw).1⟩
  have hNv_split : B₂.card + (Nv ∩ Nu).card = Nv.card :=
    Finset.card_sdiff_add_card_inter Nv Nu
  change Nv.card + 1 ≤ κ
  omega

/-- **Corollary (`r₁` High-Degree Isolation):**
Any `v ∈ R₁` with `κ ≤ |N_I(v)|` is completely isolated from `R₀ \ {r₀}`:
it has **no edges** to `R₀ \ {r₀}` and shares **no `I`-neighbor** with `R₀ \ {r₀}`. -/
theorem r1_high_deg_isolated_from_r0 {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {I X : Finset V} (hI_indep : G.IsIndepSet (I : Set V))
    (hXI : X ⊆ I) (hX_card : X.card = κ + 1)
    {r₀ u v : V} (hr0_notI : r₀ ∉ I) (hu_notI : u ∉ I) (hv_notI : v ∉ I)
    (hr0u : r₀ ≠ u) (huv : u ≠ v)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_all : ∀ i ∈ I, G.Adj r₀ i → i ∈ X)
    (hu_in_R0 : G.Adj r₀ u ∨ ∃ x ∈ X, G.Adj u x)
    (hv_no_X : ∀ x ∈ X, ¬ G.Adj v x)
    (hv_high : κ ≤ (I.filter (fun i => G.Adj v i)).card) :
    ¬ G.Adj u v ∧ ∀ y ∈ I, ¬ (G.Adj u y ∧ G.Adj v y) := by
  refine ⟨fun hadj => ?_, fun y hyI hy => ?_⟩
  · have := r0_r1_boundary_deg_le htree hI_indep hXI hX_card hr0_notI hu_notI hv_notI hr0u huv
      hX_adj hX_all hu_in_R0 hv_no_X (Or.inl hadj)
    omega
  · have := r0_r1_boundary_deg_le htree hI_indep hXI hX_card hr0_notI hu_notI hv_notI hr0u huv
      hX_adj hX_all hu_in_R0 hv_no_X (Or.inr ⟨y, hyI, hy.1, hy.2⟩)
    omega

end ProofGen.Conjecture199.GapEx1PrimeR0
