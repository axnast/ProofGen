import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2K

/-!
# WOWII Conjecture 199 — Tight-Case `(Gap-Ex1')` `m = 2κ` Bridge & No-Full-`Y` Theorem (Module #136)

Glues `m2k_pure_partition_impossible` and `dY_cancellation_lemma` (Module #19)
for the exact `m = 2κ` tight case of corrected `(Gap-Ex1')` (`|R| = 2κ`,
`|I| = 2κ + 1`, `δ_I ≥ κ`, `TreeLe G (κ + 2)`):

1. **`m2k_exists_bridge_vertex`**:
   Given `X ⊆ I` of size `κ + 1` and `Y = I \ X` of size `κ`, there **must**
   exist a bridge vertex `r ∈ R` having at least one neighbor in `X` AND at
   least one neighbor in `Y`.
2. **`m2k_no_full_Y_vertex`**:
   If `r₀ ∈ R` has `N_I(r₀) = X` (`|X| = κ + 1`), then **NO** vertex `r₁ ∈ R`
   can satisfy `N_I(r₁) = Y` (`∀ y ∈ Y, G.Adj r₁ y` and `∀ x ∈ X, ¬ G.Adj r₁ x`)!
   Indeed, the bridge vertex `r` shares a neighbor in `X` with `r₀` and a
   neighbor in `Y` with `r₁`, so `dY_cancellation_lemma` forces `|Y| + 1 ≤ κ`,
   contradicting `|Y| = κ`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KNoFullY

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Existence of a bridge vertex in `m = 2κ` (Module #136):**
In any connected graph partitioned into `R` (`|R| = 2κ`) and independent `I`
(`|I| = 2κ + 1`) with `δ_I ≥ κ` and `TreeLe G (κ + 2)`, for ANY split
`I = X ∪ Y` with `|X| = κ + 1`, `|Y| = κ`, there exists `r ∈ R` adjacent to
at least one vertex in `X` and at least one vertex in `Y`. -/
theorem m2k_exists_bridge_vertex {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    (hdegI : ∀ i ∈ I, κ ≤ (R.filter (fun r => G.Adj i r)).card) :
    ∃ r ∈ R, (∃ x ∈ X, G.Adj r x) ∧ (∃ y ∈ Y, G.Adj r y) := by
  classical
  by_contra hno
  have hpure : ∀ r ∈ R, (∀ y ∈ Y, ¬ G.Adj r y) ∨ (∀ x ∈ X, ¬ G.Adj r x) := by
    intro r hrR
    by_contra hbad
    push Not at hbad
    obtain ⟨⟨y, hyY, hry⟩, ⟨x, hxX, hrx⟩⟩ := hbad
    exact hno ⟨r, hrR, ⟨x, hxX, hrx⟩, ⟨y, hyY, hry⟩⟩
  exact m2k_pure_partition_impossible hκ hconn htree hpart hI_indep hR_card
    hX_card hY_card hXY_union hdisjXY hdegI hpure

/-- **No full-`Y` vertex in `m = 2κ` (Module #136):**
If `r₀ ∈ R` satisfies `N_I(r₀) = X` (`|X| = κ + 1`), then NO vertex `r₁ ∈ R`
can satisfy `N_I(r₁) = Y` (`|Y| = κ`, disjoint from `X`). -/
theorem m2k_no_full_Y_vertex {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    (hY_adj : ∀ y ∈ Y, G.Adj r₁ y)
    (hY_noX : ∀ x ∈ X, ¬ G.Adj r₁ x) :
    False := by
  obtain ⟨r, hrR, ⟨x, hxX, hrx⟩, ⟨y, hyY, hry⟩⟩ :=
    m2k_exists_bridge_vertex hκ hconn htree hpart hI_indep hR_card hX_card hY_card
      hXI hYI hdisjXY hXY_union hdegI
  have hr0_notI : r₀ ∉ I := fun h => (hpart r₀).mp h hr0R
  have hr1_notI : r₁ ∉ I := fun h => (hpart r₁).mp h hr1R
  have hr_notI : r ∉ I := fun h => (hpart r).mp h hrR
  have hr0r : r₀ ≠ r := fun he => hX_noY y hyY (he ▸ hry)
  have hrr1 : r ≠ r₁ := fun he => hY_noX x hxX (he ▸ hrx)
  have hX_all : ∀ i ∈ I, G.Adj r₀ i → i ∈ X := by
    intro i hi hri
    rw [← hXY_union, Finset.mem_union] at hi
    exact hi.resolve_right (fun hy => hX_noY i hy hri)
  have hY_all : ∀ i ∈ I, G.Adj r₁ i → i ∈ Y := by
    intro i hi hri
    rw [← hXY_union, Finset.mem_union] at hi
    exact hi.resolve_left (fun hx => hY_noX i hx hri)
  have hle := dY_cancellation_lemma htree hI_indep hr0_notI hr1_notI hr_notI
    hr0r hrr1 hXI hYI hdisjXY hX_card hX_adj hX_all hY_adj hY_all
    ⟨x, hxX, hrx⟩ ⟨y, hyY, hry⟩
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KNoFullY
