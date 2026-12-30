import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KBalance

/-!
# WOWII Conjecture 199 — Tight-Case `(Gap-Ex1')` `m = 2κ` Global `Y`-Edge Bound (Module #138)

Glues Module #137 (`GapEx1PrimeM2KBalance`) across the full partition `R = R₀ ⊔ R₁`
(where `R₁ = {r ∈ R | ∃ x ∈ X, G.Adj r x}` and `R₀ = R \ R₁`):

1. **`m2k_R0_degY_sum_le`**:
   `∑ r ∈ R₀, |N_Y(r)| ≤ R₀.card * (κ - 1)` (from `m2k_degY_le_kappa_sub_one_of_disj_X`).
2. **`m2k_R1_erase_degY_sum_le`**:
   `∑ r ∈ R₁.erase r₀, |N_Y(r)| ≤ (R₁.erase r₀).card * κ`
   (from `degX_gt_degY_of_share_X` and `|N_X(r)| ≤ |X| = κ + 1`).
3. **`m2k_global_Y_edge_upper`**:
   `∑ r ∈ R, |N_Y(r)| ≤ (2 * κ - R₁.card) * (κ - 1) + (R₁.card - 1) * κ`.
4. **`m2k_kappa1_forces_R1_eq_2`**:
   For `κ = 1` (`|R| = 2, |I| = 3, |X| = 2, |Y| = 1`), forces **`R₁.card = 2`**
   (the unique non-`r₀` vertex MUST be a bridge vertex hitting both `X` and `Y`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KGlobal

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KNoFullY
open ProofGen.Conjecture199.GapEx1PrimeM2KBalance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`R₀` summed `Y`-degree bound (Module #138):**
`∑ r ∈ R \ R₁, |N_Y(r)| ≤ (R \ R₁).card * (κ - 1)`. -/
theorem m2k_R0_degY_sum_le {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
    ∑ r ∈ R \ R₁, (Y.filter (fun y => G.Adj r y)).card ≤ (R \ R₁).card * (κ - 1) := by
  intro R₁
  calc ∑ r ∈ R \ R₁, (Y.filter (fun y => G.Adj r y)).card
      ≤ ∑ _r ∈ R \ R₁, (κ - 1) := Finset.sum_le_sum (fun r hr => by
          have hrR : r ∈ R := (Finset.mem_sdiff.mp hr).1
          have hnoX : ∀ x ∈ X, ¬ G.Adj r x := fun x hx hrx =>
            (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hrR, x, hx, hrx⟩)
          exact m2k_degY_le_kappa_sub_one_of_disj_X hκ hconn htree hpart hI_indep
            hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hrR
            hX_adj hX_noY hnoX)
    _ = (R \ R₁).card * (κ - 1) := by simp

/-- **`R₁ \ {r₀}` summed `Y`-degree bound (Module #138):**
`∑ r ∈ R₁.erase r₀, |N_Y(r)| ≤ (R₁.erase r₀).card * κ`. -/
theorem m2k_R1_erase_degY_sum_le {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {R I X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hX_card : X.card = κ + 1)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    (hXY_union : X ∪ Y = I)
    {r₀ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y) :
    let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
    ∑ r ∈ R₁.erase r₀, (Y.filter (fun y => G.Adj r y)).card ≤ (R₁.erase r₀).card * κ := by
  intro R₁
  calc ∑ r ∈ R₁.erase r₀, (Y.filter (fun y => G.Adj r y)).card
      ≤ ∑ _r ∈ R₁.erase r₀, κ := Finset.sum_le_sum (fun r hr => by
          have hrR1 : r ∈ R₁ := (Finset.mem_erase.mp hr).2
          have hgt := degX_gt_degY_of_share_X htree hpart hI_indep hX_card hXI hYI
            hdisjXY hXY_union hr0R (Finset.mem_filter.mp hrR1).1 hX_adj hX_noY
            (Finset.mem_filter.mp hrR1).2
          have hleX : (X.filter (fun x => G.Adj r x)).card ≤ κ + 1 :=
            (Finset.card_filter_le X _).trans hX_card.le
          omega)
    _ = (R₁.erase r₀).card * κ := by simp

/-- **Global `Y`-edge upper bound across all of `R` (Module #138):**
`∑ r ∈ R, |N_Y(r)| ≤ (2κ - |R₁|)(κ - 1) + (|R₁| - 1)κ`. -/
theorem m2k_global_Y_edge_upper {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
    ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card ≤
      (2 * κ - R₁.card) * (κ - 1) + (R₁.card - 1) * κ := by
  intro R₁
  have hsub : R₁ ⊆ R := Finset.filter_subset _ _
  have hsplit : ∑ r ∈ R \ R₁, (Y.filter (fun y => G.Adj r y)).card +
      ∑ r ∈ R₁, (Y.filter (fun y => G.Adj r y)).card =
      ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card :=
    Finset.sum_sdiff hsub
  have hr0_R1 : r₀ ∈ R₁ := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    exact Finset.mem_filter.mpr ⟨hr0R, x0, hx0, hX_adj x0 hx0⟩
  have hY_r0 : (Y.filter (fun y => G.Adj r₀ y)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hX_noY
  have hsum_R1 : ∑ r ∈ R₁, (Y.filter (fun y => G.Adj r y)).card =
      ∑ r ∈ R₁.erase r₀, (Y.filter (fun y => G.Adj r y)).card := by
    rw [← Finset.add_sum_erase R₁ _ hr0_R1, hY_r0, zero_add]
  have h0_le := m2k_R0_degY_sum_le hκ hconn htree hpart hI_indep hR_card hX_card hY_card
    hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  have h1_le := m2k_R1_erase_degY_sum_le htree hpart hI_indep hX_card hXI hYI
    hdisjXY hXY_union hr0R hX_adj hX_noY
  have hR0_card : (R \ R₁).card = 2 * κ - R₁.card := by
    rw [Finset.card_sdiff_of_subset hsub, hR_card]
  have hR1e_card : (R₁.erase r₀).card = R₁.card - 1 := Finset.card_erase_of_mem hr0_R1
  change ∑ r ∈ R \ R₁, (Y.filter (fun y => G.Adj r y)).card ≤ (R \ R₁).card * (κ - 1) at h0_le
  change ∑ r ∈ R₁.erase r₀, (Y.filter (fun y => G.Adj r y)).card ≤ (R₁.erase r₀).card * κ at h1_le
  rw [← hsplit, hsum_R1]
  rw [hR0_card] at h0_le
  rw [hR1e_card] at h1_le
  exact Nat.add_le_add h0_le h1_le

/-- **`κ = 1` (`m = 2`) exact consequence (Module #138):**
The unique vertex of `R` other than `r₀` must hit both `X` and `Y` (`R₁.card = 2`). -/
theorem m2k_kappa1_forces_R1_eq_2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (htree : TreeLe G 3)
    {R I X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hR_card : R.card = 2)
    (hX_card : X.card = 2)
    (hY_card : Y.card = 1)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    (hXY_union : X ∪ Y = I)
    (hdegI : ∀ i ∈ I, 1 ≤ (R.filter (fun r => G.Adj i r)).card)
    {r₀ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y) :
    (R.filter (fun r => ∃ x ∈ X, G.Adj r x)).card = 2 := by
  let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
  have hle : R₁.card ≤ 2 := (Finset.card_filter_le R _).trans hR_card.le
  have hlo : 1 ≤ ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card := by
    have hswap := sum_filter_adj_comm (G := G) Y R
    rw [← hswap]
    calc 1 = ∑ _y ∈ Y, 1 := by simp [hY_card]
      _ ≤ ∑ y ∈ Y, (R.filter (fun r => G.Adj y r)).card :=
          Finset.sum_le_sum (fun y hy => hdegI y (hYI hy))
  have hhi := m2k_global_Y_edge_upper (κ := 1) le_rfl hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card ≤
    (2 * 1 - R₁.card) * (1 - 1) + (R₁.card - 1) * 1 at hhi
  change R₁.card = 2
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KGlobal
