import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KHalf

/-!
# WOWII Conjecture 199 — All-`κ` `R₀` Nonemptiness in `m = 2κ` (Module #140)

Immediate striking corollary of Module #139 (`m2k_global_Y_edge_upper_sharp`):
If `R₀ = R \ R₁` were empty (`|R₁| = 2κ`), then

    `2 * e(Y, R) ≤ 2 * (2κ - 1) * (κ / 2) ≤ (2κ - 1) * κ < 2κ²`,

contradicting `κ² ≤ e(Y, R)`!

**Main theorems (all `κ ≥ 1`, zero `sorry`, zero custom axioms):**
1. **`m2k_R1_lt_2k`**: `R₁.card < 2 * κ`.
2. **`m2k_exists_R0_vertex`**: there ALWAYS exists `r₁ ∈ R` with
   `∀ x ∈ X, ¬ G.Adj r₁ x` AND `|N_Y(r₁)| ≤ κ - 1`!
3. **`m2k_kappa4_R0_ge_2`**: for `κ = 4` (`m = 8`), `2 ≤ (R \ R₁).card`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KR0Nonempty

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KBalance
open ProofGen.Conjecture199.GapEx1PrimeM2KHalf

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`κ` strict upper bound `|R₁| < 2κ` (Module #140):**
In the `m = 2κ` tight case of corrected `(Gap-Ex1')` with `N_I(r₀) = X` (`|X| = κ + 1`),
`R₁ = {r ∈ R | ∃ x ∈ X, G.Adj r x}` cannot exhaust `R`. -/
theorem m2k_R1_lt_2k {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    (R.filter (fun r => ∃ x ∈ X, G.Adj r x)).card < 2 * κ := by
  let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
  have hR1_le : R₁.card ≤ 2 * κ := (Finset.card_filter_le R _).trans hR_card.le
  have hlo : κ * κ ≤ ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card := by
    have hswap := sum_filter_adj_comm (G := G) Y R
    rw [← hswap]
    calc κ * κ = ∑ _y ∈ Y, κ := by simp [hY_card]
      _ ≤ ∑ y ∈ Y, (R.filter (fun r => G.Adj y r)).card :=
          Finset.sum_le_sum (fun y hy => hdegI y (hYI hy))
  have hhi := m2k_global_Y_edge_upper_sharp hκ hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card ≤
    (2 * κ - R₁.card) * (κ - 1) + (R₁.card - 1) * (κ / 2) at hhi
  by_contra hge
  have hge' : 2 * κ ≤ R₁.card := Nat.le_of_not_lt hge
  have hEq : R₁.card = 2 * κ := Nat.le_antisymm hR1_le hge'
  rw [hEq, Nat.sub_self, zero_mul, zero_add] at hhi
  have h2 : 2 * (κ * κ) ≤ (2 * κ - 1) * (2 * (κ / 2)) := by
    calc 2 * (κ * κ) ≤ 2 * ((2 * κ - 1) * (κ / 2)) := by omega
      _ = (2 * κ - 1) * (2 * (κ / 2)) := Nat.mul_left_comm 2 (2 * κ - 1) (κ / 2)
  have hhalf : 2 * (κ / 2) ≤ κ := Nat.mul_div_le κ 2
  have h3 : (2 * κ - 1) * (2 * (κ / 2)) ≤ (2 * κ - 1) * κ :=
    Nat.mul_le_mul_left _ hhalf
  have h4 : (2 * κ - 1) * κ < (2 * κ) * κ :=
    Nat.mul_lt_mul_of_pos_right (by omega : 2 * κ - 1 < 2 * κ) (by omega : 0 < κ)
  rw [Nat.mul_assoc] at h4
  exact absurd (lt_of_le_of_lt (h2.trans h3) h4) (lt_irrefl _)

/-- **All-`κ` existence of a disjoint-from-`X` vertex with `|N_Y(r₁)| ≤ κ - 1` (Module #140):**
There always exists `r₁ ∈ R` with no neighbors in `X` and at most `κ - 1` neighbors in `Y`. -/
theorem m2k_exists_R0_vertex {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    ∃ r₁ ∈ R, (∀ x ∈ X, ¬ G.Adj r₁ x) ∧ (Y.filter (fun y => G.Adj r₁ y)).card ≤ κ - 1 := by
  let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
  have hlt : R₁.card < R.card := by
    rw [hR_card]
    exact m2k_R1_lt_2k hκ hconn htree hpart hI_indep hR_card hX_card hY_card
      hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  obtain ⟨r₁, hr1R, hr1_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hnoX : ∀ x ∈ X, ¬ G.Adj r₁ x := fun x hx hrx =>
    hr1_not (Finset.mem_filter.mpr ⟨hr1R, x, hx, hrx⟩)
  exact ⟨r₁, hr1R, hnoX, m2k_degY_le_kappa_sub_one_of_disj_X hκ hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hr1R hX_adj hX_noY hnoX⟩

/-- **For `κ = 4` (`m = 8`), `|R₀| ≥ 2` unconditionally (Module #140).** -/
theorem m2k_kappa4_R0_ge_2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (htree : TreeLe G 6)
    {R I X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hR_card : R.card = 8)
    (hX_card : X.card = 5)
    (hY_card : Y.card = 4)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    (hXY_union : X ∪ Y = I)
    (hdegI : ∀ i ∈ I, 4 ≤ (R.filter (fun r => G.Adj i r)).card)
    {r₀ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y) :
    2 ≤ (R \ R.filter (fun r => ∃ x ∈ X, G.Adj r x)).card := by
  let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
  have hsub : R₁ ⊆ R := Finset.filter_subset _ _
  have hR0_card : (R \ R₁).card = 8 - R₁.card := by
    rw [Finset.card_sdiff_of_subset hsub, hR_card]
  have hlo : 16 ≤ ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card := by
    have hswap := sum_filter_adj_comm (G := G) Y R
    rw [← hswap]
    calc 16 = ∑ _y ∈ Y, 4 := by simp [hY_card]
      _ ≤ ∑ y ∈ Y, (R.filter (fun r => G.Adj y r)).card :=
          Finset.sum_le_sum (fun y hy => hdegI y (hYI hy))
  have hhi := m2k_global_Y_edge_upper_sharp (κ := 4) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card ≤
    (2 * 4 - R₁.card) * (4 - 1) + (R₁.card - 1) * (4 / 2) at hhi
  change 2 ≤ (R \ R₁).card
  rw [hR0_card]
  have hR1_le : R₁.card ≤ 8 := (Finset.card_filter_le R _).trans hR_card.le
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KR0Nonempty
