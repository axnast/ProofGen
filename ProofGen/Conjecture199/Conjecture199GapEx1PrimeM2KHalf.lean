import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KGlobal

/-!
# WOWII Conjecture 199 — Sharp `κ / 2` Bound Killing `κ = 1, 2, 3` in `m = 2κ` (Module #139)

Combines Module #137 (`degX_gt_degY_of_share_X`: `|N_Y(r)| + 1 ≤ |N_X(r)|`)
with the star tree bound (`card_indep_nbrs_le_of_tree_le`: `|N_I(r)| ≤ κ + 1`)
for every `r ∈ R₁ \ {r₀}`:

    `2 * |N_Y(r)| + 1 ≤ |N_X(r)| + |N_Y(r)| = |N_I(r)| ≤ κ + 1`
    `⇒ |N_Y(r)| ≤ κ / 2`.

Plugging this into the partition `R = R₀ ⊔ (R₁ \ {r₀}) ⊔ {r₀}` with
`|R₀| = 2κ - |R₁| ≤ κ` and `|R₁| ≥ κ`:

    `κ² ≤ e(Y, R) ≤ (2κ - |R₁|)(κ - 1) + (|R₁| - 1)(κ / 2)`.

**Consequences proved unconditionally (zero `sorry`, zero custom axioms):**
1. **`degY_le_half_kappa_of_share_X`**: `|N_Y(r)| ≤ κ / 2` for every `r ∈ R₁ \ {r₀}`.
2. **`m2k_global_Y_edge_upper_sharp`**:
   `∑ r ∈ R, |N_Y(r)| ≤ (2κ - |R₁|)(κ - 1) + (|R₁| - 1)(κ / 2)`.
3. **`m2k_kappa_ge_4_of_full_X`**:
   **Completely eliminates `κ = 1` (`m = 2`), `κ = 2` (`m = 4`), AND `κ = 3` (`m = 6`)**
   in one unified theorem!
   - `κ = 1`: `e(Y, R) ≤ 0 < 1`
   - `κ = 2`: `e(Y, R) ≤ 3 < 4`
   - `κ = 3`: `e(Y, R) ≤ 8 < 9`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KHalf

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KBalance
open ProofGen.Conjecture199.GapEx1PrimeM2KGlobal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Sharp `κ / 2` bound for every `r ∈ R₁ \ {r₀}` (Module #139):**
`2 * |N_Y(r)| ≤ κ` (equivalently `|N_Y(r)| ≤ κ / 2`). -/
theorem degY_le_half_kappa_of_share_X {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {R I X Y : Finset V}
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
    (Y.filter (fun y => G.Adj r y)).card ≤ κ / 2 := by
  let NX := X.filter (fun x => G.Adj r x)
  let NY := Y.filter (fun y => G.Adj r y)
  have hgt : NY.card + 1 ≤ NX.card :=
    degX_gt_degY_of_share_X htree hpart hI_indep hX_card hXI hYI hdisjXY hXY_union
      hr0R hrR hX_adj hX_noY hshareX
  have hdisjN : Disjoint NX NY :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjXY
  have hsubI : NX ∪ NY ⊆ I :=
    Finset.union_subset ((Finset.filter_subset _ _).trans hXI) ((Finset.filter_subset _ _).trans hYI)
  have hsum_le : (NX ∪ NY).card ≤ κ + 1 := by
    have := card_indep_nbrs_le_of_tree_le htree
      (fun hm => (hpart r).mp (hsubI hm) hrR)
      (hI_indep.mono (fun v hv => hsubI hv))
      (fun a ha => by
        rcases Finset.mem_union.mp ha with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · exact (Finset.mem_filter.mp h2).2)
    omega
  rw [Finset.card_union_of_disjoint hdisjN] at hsum_le
  change NY.card ≤ κ / 2
  omega

/-- **Sharp global `Y`-edge upper bound across all of `R` (Module #139):**
`∑ r ∈ R, |N_Y(r)| ≤ (2κ - |R₁|)(κ - 1) + (|R₁| - 1)(κ / 2)`. -/
theorem m2k_global_Y_edge_upper_sharp {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
      (2 * κ - R₁.card) * (κ - 1) + (R₁.card - 1) * (κ / 2) := by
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
  change ∑ r ∈ R \ R₁, (Y.filter (fun y => G.Adj r y)).card ≤ (R \ R₁).card * (κ - 1) at h0_le
  have h1_le : ∑ r ∈ R₁.erase r₀, (Y.filter (fun y => G.Adj r y)).card ≤
      (R₁.erase r₀).card * (κ / 2) := by
    calc ∑ r ∈ R₁.erase r₀, (Y.filter (fun y => G.Adj r y)).card
        ≤ ∑ _r ∈ R₁.erase r₀, (κ / 2) := Finset.sum_le_sum (fun r hr => by
            have hrR1 : r ∈ R₁ := (Finset.mem_erase.mp hr).2
            exact degY_le_half_kappa_of_share_X htree hpart hI_indep hX_card hXI hYI
              hdisjXY hXY_union hr0R (Finset.mem_filter.mp hrR1).1 hX_adj hX_noY
              (Finset.mem_filter.mp hrR1).2)
      _ = (R₁.erase r₀).card * (κ / 2) := by simp
  have hR0_card : (R \ R₁).card = 2 * κ - R₁.card := by
    rw [Finset.card_sdiff_of_subset hsub, hR_card]
  have hR1e_card : (R₁.erase r₀).card = R₁.card - 1 := Finset.card_erase_of_mem hr0_R1
  rw [← hsplit, hsum_R1]
  rw [hR0_card] at h0_le
  rw [hR1e_card] at h1_le
  exact Nat.add_le_add h0_le h1_le

/-- **Eliminates `κ = 1, 2, 3` (`m = 2, 4, 6`) unconditionally (Module #139):**
In the `m = 2κ` tight case of corrected `(Gap-Ex1')`, if `r₀ ∈ R` satisfies
`N_I(r₀) = X` (`|X| = κ + 1`), then **`4 ≤ κ`**. -/
theorem m2k_kappa_ge_4_of_full_X {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    4 ≤ κ := by
  let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
  have hR1_ge : κ ≤ R₁.card := m2k_card_R1_ge_kappa hX_card hXI hdegI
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
  by_contra hlt
  have hcases : κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
  rcases hcases with rfl | rfl | rfl <;> omega

end ProofGen.Conjecture199.GapEx1PrimeM2KHalf
