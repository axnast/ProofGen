import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KR0NoAdj

/-!
# WOWII Conjecture 199 — Tight-Case `(Gap-Ex1')` `m = 2κ` `R = F ⊔ B ⊔ R₀` Decomposition (Module #142)

Refines the `R = R₀ ⊔ R₁` split of Modules #137–#141 into the exact **3-way
partition** `R = F ⊔ B ⊔ R₀`:
- `F  := {r ∈ R | ∀ x ∈ X, G.Adj r x}` (full-`X` vertices, containing `r₀`),
- `B  := {r ∈ R | (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x)}` (partial-`X`),
- `R₀ := {r ∈ R | ∀ x ∈ X, ¬ G.Adj r x}` (zero-`X` vertices).

**Main theorems (all `κ ≥ 1`, zero `sorry`, zero custom axioms):**
1. **`m2k_full_X_no_Y`**: every `f ∈ F` has `∀ y ∈ Y, ¬ G.Adj f y`.
2. **`m2k_full_X_no_adj_R0`**: every `f ∈ F` has `∀ r ∈ R₀, ¬ G.Adj f r`.
3. **`m2k_exists_partial_bridge`**: there ALWAYS exists `b ∈ B` hitting `Y`
   (i.e. `b` hits `X`, misses `X`, AND hits `Y`)!
4. **`m2k_FBR0_Y_edge_upper`**:
   `κ * κ ≤ B.card * (κ / 2) + R₀.card * (κ - 1)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KFBR0

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KNoFullY
open ProofGen.Conjecture199.GapEx1PrimeM2KBalance
open ProofGen.Conjecture199.GapEx1PrimeM2KHalf
open ProofGen.Conjecture199.GapEx1PrimeM2KR0NoAdj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Every full-`X` vertex `f ∈ R` has zero neighbors in `Y` (Module #142).** -/
theorem m2k_full_X_no_Y {G : SimpleGraph V} {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {R I X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hX_card : X.card = κ + 1)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    {f : V} (hfR : f ∈ R)
    (hfull : ∀ x ∈ X, G.Adj f x) :
    ∀ y ∈ Y, ¬ G.Adj f y := by
  intro y hyY hfy
  have hy_notX : y ∉ X := Finset.disjoint_left.mp hdisjXY.symm hyY
  have hsubI : insert y X ⊆ I := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvX
    · exact hYI hyY
    · exact hXI hvX
  have hle := card_indep_nbrs_le_of_tree_le htree
    (fun hm => (hpart f).mp (hsubI hm) hfR)
    (hI_indep.mono (fun v hv => hsubI hv))
    (fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hvX
      · exact hfy
      · exact hfull v hvX)
  rw [Finset.card_insert_of_notMem hy_notX, hX_card] at hle
  omega

/-- **Every full-`X` vertex `f ∈ R` has zero edges to `R₀` (Module #142).** -/
theorem m2k_full_X_no_adj_R0 {G : SimpleGraph V} {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {R I X : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hX_card : X.card = κ + 1)
    (hXI : X ⊆ I)
    {f r : V} (hfR : f ∈ R) (hrR : r ∈ R)
    (hfull : ∀ x ∈ X, G.Adj f x)
    (hnoX : ∀ x ∈ X, ¬ G.Adj r x) :
    ¬ G.Adj f r :=
  no_adj_full_X_to_disj_X htree
    (hI_indep.mono (fun v hv => hXI hv)) hX_card
    (fun h => (hpart f).mp (hXI h) hfR)
    (fun h => (hpart r).mp (hXI h) hrR)
    hfull hnoX

/-- **A partial-`X` bridge vertex ALWAYS exists in `m = 2κ` (Module #142):**
There exists `b ∈ R` that hits `X`, misses at least one vertex of `X`, AND hits `Y`. -/
theorem m2k_exists_partial_bridge {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    ∃ b ∈ R, (∃ x ∈ X, G.Adj b x) ∧ (∃ x ∈ X, ¬ G.Adj b x) ∧ (∃ y ∈ Y, G.Adj b y) := by
  obtain ⟨b, hbR, hX, hY⟩ :=
    m2k_exists_bridge_vertex hκ hconn htree hpart hI_indep hR_card hX_card hY_card
      hXI hYI hdisjXY hXY_union hdegI
  refine ⟨b, hbR, hX, ?_, hY⟩
  by_contra hall
  push Not at hall
  obtain ⟨y, hyY, hby⟩ := hY
  exact m2k_full_X_no_Y htree hpart hI_indep hX_card hXI hYI hdisjXY hbR hall y hyY hby

/-- **`F ⊔ B ⊔ R₀` global `Y`-edge inequality (Module #142):**
`κ² ≤ |B| * (κ / 2) + |R₀| * (κ - 1)`. -/
theorem m2k_FBR0_Y_edge_upper {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    let B  := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
    let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
    κ * κ ≤ B.card * (κ / 2) + R₀.card * (κ - 1) := by
  intro B R₀
  let F := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  have hlo : κ * κ ≤ ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card := by
    have hswap := sum_filter_adj_comm (G := G) Y R
    rw [← hswap]
    calc κ * κ = ∑ _y ∈ Y, κ := by simp [hY_card]
      _ ≤ ∑ y ∈ Y, (R.filter (fun r => G.Adj y r)).card :=
          Finset.sum_le_sum (fun y hy => hdegI y (hYI hy))
  have hsum_F : ∑ r ∈ F, (Y.filter (fun y => G.Adj r y)).card = 0 := by
    refine Finset.sum_eq_zero (fun f hf => ?_)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact m2k_full_X_no_Y htree hpart hI_indep hX_card hXI hYI hdisjXY
      (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2
  have hsum_B : ∑ r ∈ B, (Y.filter (fun y => G.Adj r y)).card ≤ B.card * (κ / 2) := by
    calc ∑ r ∈ B, (Y.filter (fun y => G.Adj r y)).card
        ≤ ∑ _r ∈ B, (κ / 2) := Finset.sum_le_sum (fun b hb =>
            degY_le_half_kappa_of_share_X htree hpart hI_indep hX_card hXI hYI hdisjXY
              hXY_union hr0R (Finset.mem_filter.mp hb).1 hX_adj hX_noY
              (Finset.mem_filter.mp hb).2.1)
      _ = B.card * (κ / 2) := by simp
  have hsum_R0 : ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card ≤ R₀.card * (κ - 1) := by
    calc ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card
        ≤ ∑ _r ∈ R₀, (κ - 1) := Finset.sum_le_sum (fun r hr =>
            m2k_degY_le_kappa_sub_one_of_disj_X hκ hconn htree hpart hI_indep
              hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R
              (Finset.mem_filter.mp hr).1 hX_adj hX_noY (Finset.mem_filter.mp hr).2)
      _ = R₀.card * (κ - 1) := by simp
  have hdisjFB : Disjoint F B := by
    rw [Finset.disjoint_left]
    intro r hf hb
    obtain ⟨x, hxX, hno⟩ := (Finset.mem_filter.mp hb).2.2
    exact hno ((Finset.mem_filter.mp hf).2 x hxX)
  have hdisjFBR : Disjoint (F ∪ B) R₀ := by
    rw [Finset.disjoint_left]
    intro r hfb hr0
    have hno := (Finset.mem_filter.mp hr0).2
    rcases Finset.mem_union.mp hfb with hf | hb
    · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      exact hno x0 hx0 ((Finset.mem_filter.mp hf).2 x0 hx0)
    · obtain ⟨x, hxX, hbx⟩ := (Finset.mem_filter.mp hb).2.1
      exact hno x hxX hbx
  have hcover : (F ∪ B) ∪ R₀ = R := by
    ext r
    simp only [Finset.mem_union, F, B, R₀, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hrR
      by_cases hX : ∃ x ∈ X, G.Adj r x
      · by_cases hno : ∃ x ∈ X, ¬ G.Adj r x
        · exact Or.inl (Or.inr ⟨hrR, hX, hno⟩)
        · push Not at hno; exact Or.inl (Or.inl ⟨hrR, hno⟩)
      · push Not at hX; exact Or.inr ⟨hrR, hX⟩
  have htot : ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card =
      ∑ r ∈ F, (Y.filter (fun y => G.Adj r y)).card +
      ∑ r ∈ B, (Y.filter (fun y => G.Adj r y)).card +
      ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card := by
    rw [← hcover, Finset.sum_union hdisjFBR, Finset.sum_union hdisjFB]
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KFBR0
