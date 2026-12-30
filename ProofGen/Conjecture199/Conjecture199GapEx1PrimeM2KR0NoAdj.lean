import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KR0Nonempty

/-!
# WOWII Conjecture 199 — Non-Adjacency of `r₀` to `R₀` & Sharpened `R₀–R₁` Bound (Module #141)

Strengthens Module #140 (`GapEx1PrimeM2KR0Nonempty`) with the exact adjacency
structure between `r₀`, `R₀ = {r ∈ R | N_X(r) = ∅}`, and `R₁ = R \ R₀`:

1. **`no_adj_full_X_to_disj_X`**:
   Under `TreeLe G (κ + 2)` alone (no `m = 2κ` or `δ_I` needed!), if `r₀` is
   complete to an independent set `X` of size `κ + 1`, then `r₀` has **NO**
   edge to any vertex `r ∉ X` that is non-adjacent to all of `X`!
   (Double star `r₀–r` with `κ + 1` leaves on `r₀` has size `κ + 3 > κ + 2`.)
2. **`m2k_r0_nbrs_in_R1`**:
   In `m = 2κ`, every neighbor of `r₀` in `R` lies in `R₁`.
3. **`m2k_exists_nonadj_R0_vertex`**:
   For **ALL `κ ≥ 1`**, there ALWAYS exists `r₁ ∈ R` with `r₁ ≠ r₀`,
   `¬ G.Adj r₀ r₁`, `∀ x ∈ X, ¬ G.Adj r₁ x`, and `|N_Y(r₁)| ≤ κ - 1`.
4. **`m2k_degY_R0_le_of_adj_or_share_R1`**:
   If `r ∈ R₀` and `r' ∈ R₁` are either adjacent or share a neighbor in `Y`, then
   **`|N_Y(r)| + |N_X(r')| ≤ κ + |N_Y(r')|`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KR0NoAdj

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KR0Nonempty

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Universal non-adjacency lemma (Module #141):**
Under `TreeLe G (κ + 2)`, if `r₀` is complete to an independent set `X` of
size `κ + 1`, then `r₀` is non-adjacent to every `r ∉ X` having no neighbors in `X`. -/
theorem no_adj_full_X_to_disj_X {G : SimpleGraph V} {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {X : Finset V} (hX_indep : G.IsIndepSet (X : Set V))
    (hX_card : X.card = κ + 1)
    {r₀ r : V} (hr0_notX : r₀ ∉ X) (hr_notX : r ∉ X)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hnoX : ∀ x ∈ X, ¬ G.Adj r x) :
    ¬ G.Adj r₀ r := by
  intro hadj
  have hle := symdiff_le_kappa_of_adj_or_share htree (G.ne_of_adj hadj)
    (Or.inl hadj) (Finset.disjoint_empty_right X)
    (by simpa using hr0_notX) (by simpa using hr_notX)
    (by simpa using hX_indep)
    hX_adj hnoX
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun _ h => (Finset.notMem_empty _ h).elim)
  simp [hX_card] at hle

/-- **Every neighbor of `r₀` in `R` lies in `R₁` (Module #141).** -/
theorem m2k_r0_nbrs_in_R1 {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {R I X : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hX_card : X.card = κ + 1)
    (hXI : X ⊆ I)
    {r₀ r : V} (hr0R : r₀ ∈ R) (hrR : r ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hadj : G.Adj r₀ r) :
    ∃ x ∈ X, G.Adj r x := by
  by_contra hno
  push Not at hno
  exact no_adj_full_X_to_disj_X htree
    (hI_indep.mono (fun v hv => hXI hv)) hX_card
    (fun h => (hpart r₀).mp (hXI h) hr0R)
    (fun h => (hpart r).mp (hXI h) hrR)
    hX_adj hno hadj

/-- **All-`κ` existence of a non-adjacent `R₀` vertex with `|N_Y(r₁)| ≤ κ - 1` (Module #141).** -/
theorem m2k_exists_nonadj_R0_vertex {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (hκ : 1 ≤ κ)
    (hconn : G.Connected)
    (htree : TreeLe G (κ + 2))
    {R I X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hR_card : R.card = 2 * κ)
    (hX_card : X.card = κ + 1)
    (hY_card : Y.card = κ)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    (hXY_union : X ∪ Y = I)
    (hdegI : ∀ i ∈ I, κ ≤ (R.filter (fun r => G.Adj i r)).card)
    {r₀ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y) :
    ∃ r₁ ∈ R, r₁ ≠ r₀ ∧ ¬ G.Adj r₀ r₁ ∧ (∀ x ∈ X, ¬ G.Adj r₁ x) ∧
      (Y.filter (fun y => G.Adj r₁ y)).card ≤ κ - 1 := by
  obtain ⟨r₁, hr1R, hnoX, hdeg⟩ :=
    m2k_exists_R0_vertex hκ hconn htree hpart hI_indep hR_card hX_card hY_card
      hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  have hne : r₁ ≠ r₀ := by
    intro he
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    exact hnoX x0 hx0 (he ▸ hX_adj x0 hx0)
  have hnoAdj : ¬ G.Adj r₀ r₁ :=
    no_adj_full_X_to_disj_X htree
      (hI_indep.mono (fun v hv => hXI hv)) hX_card
      (fun h => (hpart r₀).mp (hXI h) hr0R)
      (fun h => (hpart r₁).mp (hXI h) hr1R)
      hX_adj hnoX
  exact ⟨r₁, hr1R, hne, hnoAdj, hnoX, hdeg⟩

/-- **Sharpened `R₀–R₁` degree bound (Module #141):**
If `r ∈ R₀` (`N_X(r) = ∅`) and `r' ∈ R₁` are either adjacent or share a
neighbor in `Y`, then `|N_Y(r)| + |N_X(r')| ≤ κ + |N_Y(r')|`. -/
theorem m2k_degY_R0_le_of_adj_or_share_R1 {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {R I X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    {r r' : V} (hrR : r ∈ R) (hr'R : r' ∈ R) (hne : r' ≠ r)
    (hnoX : ∀ x ∈ X, ¬ G.Adj r x)
    (hlink : G.Adj r' r ∨ ∃ y ∈ Y, G.Adj r' y ∧ G.Adj r y) :
    (Y.filter (fun y => G.Adj r y)).card + (X.filter (fun x => G.Adj r' x)).card ≤
      κ + (Y.filter (fun y => G.Adj r' y)).card := by
  let A₁ := X.filter (fun x => G.Adj r' x)
  let NY := Y.filter (fun y => G.Adj r y)
  let NY' := Y.filter (fun y => G.Adj r' y)
  let A₂ := NY \ NY'
  have hdisjA : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact Finset.disjoint_left.mp hdisjXY
      (Finset.mem_filter.mp hv1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv2).1).1
  have hsubI : A₁ ∪ A₂ ⊆ I :=
    Finset.union_subset ((Finset.filter_subset _ _).trans hXI)
      ((Finset.sdiff_subset.trans (Finset.filter_subset _ _)).trans hYI)
  have hbound : A₁.card + A₂.card ≤ κ :=
    symdiff_le_kappa_of_adj_or_share htree hne
      (by
        rcases hlink with hadj | ⟨y, hyY, hyr', hyr⟩
        · exact Or.inl hadj
        · refine Or.inr ⟨y, ?_, hyr', hyr, ?_⟩
          · intro hm
            rcases Finset.mem_union.mp hm with h1 | h2
            · exact Finset.disjoint_left.mp hdisjXY (Finset.mem_filter.mp h1).1 hyY
            · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨hyY, hyr'⟩)
          · exact hI_indep.mono (fun v hv => by
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact hYI hyY
              · exact hsubI hv'))
      hdisjA
      (fun hm => (hpart r').mp (hsubI hm) hr'R)
      (fun hm => (hpart r).mp (hsubI hm) hrR)
      (hI_indep.mono (fun v hv => hsubI hv))
      (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun a ha => hnoX a (Finset.mem_filter.mp ha).1)
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2)
      (fun a ha h => (Finset.mem_sdiff.mp ha).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1, h⟩))
  have hsdiff := Finset.card_sdiff_add_card_inter NY NY'
  have hinter : (NY ∩ NY').card ≤ NY'.card := Finset.card_le_card Finset.inter_subset_right
  change A₂.card + (NY ∩ NY').card = NY.card at hsdiff
  change NY.card + A₁.card ≤ κ + NY'.card
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KR0NoAdj
