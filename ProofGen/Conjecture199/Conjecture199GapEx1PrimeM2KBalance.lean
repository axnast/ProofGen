import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KNoFullY

/-!
# WOWII Conjecture 199 — Tight-Case `(Gap-Ex1')` `m = 2κ` Balance Inequalities (Module #137)

Strengthens Module #136 (`GapEx1PrimeM2KNoFullY`) for the `m = 2κ` tight case
of corrected `(Gap-Ex1')` (`|R| = 2κ`, `|I| = 2κ + 1`, `δ_I ≥ κ`, `TreeLe G (κ + 2)`):

Let `I = X ⊔ Y` with `|X| = κ + 1`, `|Y| = κ`, and `r₀ ∈ R` with `N_I(r₀) = X`.
1. **`degX_gt_degY_of_share_X`**:
   Every `r ∈ R` sharing at least one neighbor in `X` with `r₀` satisfies
   **`|N_Y(r)| + 1 ≤ |N_X(r)|`** (note: for `r = r₀`, `0 + 1 ≤ κ + 1`).
2. **`degX_ge_two_of_bridge`**:
   Every bridge vertex `r ∈ R` (hitting both `X` and `Y`) satisfies **`2 ≤ |N_X(r)|`**.
3. **`m2k_degY_le_kappa_sub_one_of_disj_X`**:
   Every `r₁ ∈ R` with `N_I(r₁) ⊆ Y` satisfies **`|N_Y(r₁)| ≤ κ - 1`**
   (immediate from `m2k_no_full_Y_vertex`, Module #136).
4. **`m2k_card_R1_ge_kappa`**:
   `R₁ = {r ∈ R | ∃ x ∈ X, G.Adj r x}` satisfies **`κ ≤ R₁.card`**.
5. **`m2k_edge_balance_R1`**:
   `∑ r ∈ R₁, |N_Y(r)| + R₁.card ≤ ∑ r ∈ R₁, |N_X(r)|`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KBalance

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KNoFullY

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Strict `X`-dominance for every `r ∈ R` hitting `X` (Module #137):**
If `r₀ ∈ R` has `N_I(r₀) = X` (`|X| = κ + 1`) and `r ∈ R` shares at least one
neighbor in `X` with `r₀`, then `|N_Y(r)| + 1 ≤ |N_X(r)|`. -/
theorem degX_gt_degY_of_share_X {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {I R X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hX_card : X.card = κ + 1)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    (hXY_union : X ∪ Y = I)
    {r₀ r : V} (hr0R : r₀ ∈ R) (hrR : r ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hshareX : ∃ x ∈ X, G.Adj r x) :
    (Y.filter (fun y => G.Adj r y)).card + 1 ≤ (X.filter (fun x => G.Adj r x)).card := by
  by_cases hEq : r = r₀
  · subst hEq
    have hY0 : (Y.filter (fun y => G.Adj r y)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact hX_noY
    have hXfull : X.filter (fun x => G.Adj r x) = X := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hX_adj x
    rw [hY0, hXfull, hX_card]; omega
  · obtain ⟨x0, hx0X, hx0r⟩ := hshareX
    let NX := X.filter (fun x => G.Adj r x)
    let NY := Y.filter (fun y => G.Adj r y)
    let A₁ := X \ NX
    let A₂ := NY
    have hdisjA : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact Finset.disjoint_left.mp hdisjXY (Finset.mem_sdiff.mp hv1).1
        (Finset.mem_filter.mp hv2).1
    have hsubI : insert x0 (A₁ ∪ A₂) ⊆ I := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hXI hx0X
      · rcases Finset.mem_union.mp hv' with hv1 | hv2
        · exact hXI (Finset.mem_sdiff.mp hv1).1
        · exact hYI (Finset.mem_filter.mp hv2).1
    have hx0_not : x0 ∉ A₁ ∪ A₂ := by
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr ⟨hx0X, hx0r⟩)
      · exact Finset.disjoint_left.mp hdisjXY hx0X (Finset.mem_filter.mp h2).1
    have hbound : A₁.card + A₂.card ≤ κ :=
      symdiff_le_kappa_of_adj_or_share htree (Ne.symm hEq)
        (Or.inr ⟨x0, hx0_not, hX_adj x0 hx0X, hx0r,
          hI_indep.mono (fun v hv => hsubI hv)⟩)
        hdisjA
        (fun hm => (hpart r₀).mp (hsubI (Finset.mem_insert_of_mem hm)) hr0R)
        (fun hm => (hpart r).mp (hsubI (Finset.mem_insert_of_mem hm)) hrR)
        (hI_indep.mono (fun v hv => hsubI (Finset.mem_insert_of_mem hv)))
        (fun a ha => hX_adj a (Finset.mem_sdiff.mp ha).1)
        (fun a ha hra => (Finset.mem_sdiff.mp ha).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hra⟩))
        (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun a ha => hX_noY a (Finset.mem_filter.mp ha).1)
    have hsdiff := Finset.card_sdiff_add_card_inter X NX
    have hinter : X ∩ NX = NX := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter] at hsdiff
    change A₁.card + NX.card = X.card at hsdiff
    change A₂.card + 1 ≤ NX.card
    omega

/-- **Every bridge vertex hitting both `X` and `Y` has `≥ 2` neighbors in `X` (Module #137).** -/
theorem degX_ge_two_of_bridge {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {I R X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hX_card : X.card = κ + 1)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    (hXY_union : X ∪ Y = I)
    {r₀ r : V} (hr0R : r₀ ∈ R) (hrR : r ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hshareX : ∃ x ∈ X, G.Adj r x)
    (hshareY : ∃ y ∈ Y, G.Adj r y) :
    2 ≤ (X.filter (fun x => G.Adj r x)).card := by
  obtain ⟨y, hyY, hry⟩ := hshareY
  have hy_pos : 1 ≤ (Y.filter (fun z => G.Adj r z)).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, hry⟩⟩
  have hgt := degX_gt_degY_of_share_X htree hpart hI_indep hX_card hXI hYI
    hdisjXY hXY_union hr0R hrR hX_adj hX_noY hshareX
  omega

/-- **Every `r₁ ∈ R` with no neighbors in `X` has `|N_Y(r₁)| ≤ κ - 1` (Module #137).** -/
theorem m2k_degY_le_kappa_sub_one_of_disj_X {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    {r₀ r₁ : V} (hr0R : r₀ ∈ R) (hr1R : r₁ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hY_noX : ∀ x ∈ X, ¬ G.Adj r₁ x) :
    (Y.filter (fun y => G.Adj r₁ y)).card ≤ κ - 1 := by
  have hle : (Y.filter (fun y => G.Adj r₁ y)).card ≤ κ :=
    (Finset.card_filter_le Y _).trans hY_card.le
  have hne : (Y.filter (fun y => G.Adj r₁ y)).card ≠ κ := by
    intro hEq
    have hfull : Y.filter (fun y => G.Adj r₁ y) = Y :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hY_adj : ∀ y ∈ Y, G.Adj r₁ y := fun y hy =>
      (Finset.mem_filter.mp (hfull.symm ▸ hy)).2
    exact m2k_no_full_Y_vertex hκ hconn htree hpart hI_indep hR_card hX_card hY_card
      hXI hYI hdisjXY hXY_union hdegI hr0R hr1R hX_adj hX_noY hY_adj hY_noX
  omega

/-- **`|R₁| ≥ κ` for `R₁ = {r ∈ R | ∃ x ∈ X, G.Adj r x}` (Module #137).** -/
theorem m2k_card_R1_ge_kappa {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    {R I X : Finset V}
    (hX_card : X.card = κ + 1)
    (hXI : X ⊆ I)
    (hdegI : ∀ i ∈ I, κ ≤ (R.filter (fun r => G.Adj i r)).card) :
    κ ≤ (R.filter (fun r => ∃ x ∈ X, G.Adj r x)).card := by
  classical
  let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
  have hlo : κ * (κ + 1) ≤ ∑ x ∈ X, (R₁.filter (fun r => G.Adj x r)).card := by
    calc κ * (κ + 1) = ∑ _x ∈ X, κ := by simp [hX_card, Nat.mul_comm]
      _ ≤ ∑ x ∈ X, (R₁.filter (fun r => G.Adj x r)).card :=
        Finset.sum_le_sum (fun x hx => by
          have heq : R.filter (fun r => G.Adj x r) = R₁.filter (fun r => G.Adj x r) := by
            ext r; simp only [Finset.mem_filter, R₁]
            constructor
            · rintro ⟨hrR, hxr⟩; exact ⟨⟨hrR, x, hx, hxr.symm⟩, hxr⟩
            · rintro ⟨⟨hrR, _⟩, hxr⟩; exact ⟨hrR, hxr⟩
          rw [← heq]; exact hdegI x (hXI hx))
  have hswap := sum_filter_adj_comm (G := G) X R₁
  have hhi : ∑ r ∈ R₁, (X.filter (fun x => G.Adj r x)).card ≤ R₁.card * (κ + 1) := by
    calc ∑ r ∈ R₁, (X.filter (fun x => G.Adj r x)).card
        ≤ ∑ _r ∈ R₁, (κ + 1) :=
          Finset.sum_le_sum (fun r _ => (Finset.card_filter_le X _).trans hX_card.le)
      _ = R₁.card * (κ + 1) := by simp
  exact Nat.le_of_mul_le_mul_right (by omega : κ * (κ + 1) ≤ R₁.card * (κ + 1)) (by omega)

/-- **Summed `X`-vs-`Y` edge balance on `R₁` (Module #137):**
`∑ r ∈ R₁, |N_Y(r)| + |R₁| ≤ ∑ r ∈ R₁, |N_X(r)|`. -/
theorem m2k_edge_balance_R1 {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {I R X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hX_card : X.card = κ + 1)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    (hXY_union : X ∪ Y = I)
    {r₀ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y) :
    ∑ r ∈ R.filter (fun r => ∃ x ∈ X, G.Adj r x), (Y.filter (fun y => G.Adj r y)).card +
      (R.filter (fun r => ∃ x ∈ X, G.Adj r x)).card ≤
    ∑ r ∈ R.filter (fun r => ∃ x ∈ X, G.Adj r x), (X.filter (fun x => G.Adj r x)).card := by
  let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
  calc ∑ r ∈ R₁, (Y.filter (fun y => G.Adj r y)).card + R₁.card
      = ∑ r ∈ R₁, ((Y.filter (fun y => G.Adj r y)).card + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ r ∈ R₁, (X.filter (fun x => G.Adj r x)).card :=
        Finset.sum_le_sum (fun r hr =>
          degX_gt_degY_of_share_X htree hpart hI_indep hX_card hXI hYI
            hdisjXY hXY_union hr0R (Finset.mem_filter.mp hr).1 hX_adj hX_noY
            (Finset.mem_filter.mp hr).2)

end ProofGen.Conjecture199.GapEx1PrimeM2KBalance
