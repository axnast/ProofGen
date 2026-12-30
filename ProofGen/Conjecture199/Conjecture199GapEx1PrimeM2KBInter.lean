import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KK6Pairs

/-!
# WOWII Conjecture 199 — All-`κ` `B`-Pair & Triple Common-Neighbour Theorem (Module #162)

Unifies Modules #146/#147 (`κ = 4`) and #161 (`κ = 6`) for **ALL `κ ≥ 1`**:

1. **`m2k_pair_inter_ge_of_link`**:
   Under `TreeLe G (κ + 2)`, for ANY distinct `b₁, b₂ ∉ I` with
   `|N_I(b₁)| = |N_I(b₂)| = κ + 1` that are adjacent OR share a neighbor in `I`,
   **`κ + 2 ≤ 2 * |N_I(b₁) ∩ N_I(b₂)|`**!
2. **`m2k_triple_inter_ge_one_of_pair`**:
   For ANY three subsets `N₁, N₂, N₃` of size `κ + 1` with
   `κ + 2 ≤ 2 * |N₁ ∩ N₂|` and `κ + 2 ≤ 2 * |N₁ ∩ N₃|`,
   **`1 ≤ |N₁ ∩ N₂ ∩ N₃|`**!
3. **`m2k_kappa6_B_triple_inter_ge_one`**:
   Instant corollary for the unique surviving `κ = 6, m = 12` configuration:
   any three distinct `b₁, b₂, b₃ ∈ B` share at least one neighbor in `I`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KBInter

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KK6Block
open ProofGen.Conjecture199.GapEx1PrimeM2KK6Pairs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Universal all-`κ` pair intersection bound (Module #162):**
If `b₁ ≠ b₂` outside independent `I` satisfy `|N_I(b₁)| = |N_I(b₂)| = κ + 1`
and are either adjacent or share a neighbor in `I`, then
`κ + 2 ≤ 2 * |N_I(b₁) ∩ N_I(b₂)|`. -/
theorem m2k_pair_inter_ge_of_link {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {I : Finset V} (hI_indep : G.IsIndepSet (I : Set V))
    {b₁ b₂ : V} (hb1_notI : b₁ ∉ I) (hb2_notI : b₂ ∉ I) (hne : b₁ ≠ b₂)
    (h1 : (I.filter (fun i => G.Adj b₁ i)).card = κ + 1)
    (h2 : (I.filter (fun i => G.Adj b₂ i)).card = κ + 1)
    (hlink : G.Adj b₁ b₂ ∨ ∃ x ∈ I, G.Adj b₁ x ∧ G.Adj b₂ x) :
    κ + 2 ≤ 2 * ((I.filter (fun i => G.Adj b₁ i)) ∩ (I.filter (fun i => G.Adj b₂ i))).card := by
  let N1 := I.filter (fun i => G.Adj b₁ i)
  let N2 := I.filter (fun i => G.Adj b₂ i)
  let A₁ := N1 \ N2
  let A₂ := N2 \ N1
  have hdisjA : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_sdiff.mp hv1).1
  have hsubI : A₁ ∪ A₂ ⊆ I :=
    Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
      (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  have hbound : A₁.card + A₂.card ≤ κ :=
    symdiff_le_kappa_of_adj_or_share htree hne
      (by
        rcases hlink with hadj | ⟨x, hxI, hx1, hx2⟩
        · exact Or.inl hadj
        · refine Or.inr ⟨x, ?_, hx1, hx2, hI_indep.mono (fun _ hv => by
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact hxI
            · exact hsubI hv')⟩
          intro hm
          rcases Finset.mem_union.mp hm with h1' | h2'
          · exact (Finset.mem_sdiff.mp h1').2 (Finset.mem_filter.mpr ⟨hxI, hx2⟩)
          · exact (Finset.mem_sdiff.mp h2').2 (Finset.mem_filter.mpr ⟨hxI, hx1⟩))
      hdisjA
      (fun hm => hb1_notI (hsubI hm))
      (fun hm => hb2_notI (hsubI hm))
      (hI_indep.mono (fun _ hv => hsubI hv))
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2)
      (fun a ha h => (Finset.mem_sdiff.mp ha).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1, h⟩))
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2)
      (fun a ha h => (Finset.mem_sdiff.mp ha).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1, h⟩))
  have hs1 := Finset.card_sdiff_add_card_inter N1 N2
  have hs2 := Finset.card_sdiff_add_card_inter N2 N1
  rw [Finset.inter_comm] at hs2
  change A₁.card + (N1 ∩ N2).card = N1.card at hs1
  change A₂.card + (N1 ∩ N2).card = N2.card at hs2
  change N1.card = κ + 1 at h1
  change N2.card = κ + 1 at h2
  change κ + 2 ≤ 2 * (N1 ∩ N2).card
  omega

/-- **Universal all-`κ` triple common-element lemma (Module #162):**
If `|N₁| = κ + 1`, `κ + 2 ≤ 2 * |N₁ ∩ N₂|`, and `κ + 2 ≤ 2 * |N₁ ∩ N₃|`,
then `1 ≤ |N₁ ∩ N₂ ∩ N₃|`. -/
theorem m2k_triple_inter_ge_one_of_pair {κ : ℕ} {N₁ N₂ N₃ : Finset V}
    (h1 : N₁.card = κ + 1)
    (h12 : κ + 2 ≤ 2 * (N₁ ∩ N₂).card)
    (h13 : κ + 2 ≤ 2 * (N₁ ∩ N₃).card) :
    1 ≤ (N₁ ∩ N₂ ∩ N₃).card := by
  have hsub : N₁ ∩ N₂ ⊆ (N₁ ∩ N₂ ∩ N₃) ∪ (N₁ \ N₃) := by
    intro i hi
    rcases Finset.mem_inter.mp hi with ⟨hi1, hi2⟩
    by_cases hi3 : i ∈ N₃
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hi1, hi2⟩, hi3⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi1, hi3⟩)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro i hiT hiS
    exact (Finset.mem_sdiff.mp hiS).2 (Finset.mem_inter.mp hiT).2)] at hle
  have hsdiff := Finset.card_sdiff_add_card_inter N₁ N₃
  omega

/-- **Triple common neighbour in `B` (`κ = 6, m = 12`) (Module #162).** -/
theorem m2k_kappa6_B_triple_inter_ge_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (htree : TreeLe G 8)
    {R I X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hR_card : R.card = 12)
    (hX_card : X.card = 7)
    (hY_card : Y.card = 6)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    (hXY_union : X ∪ Y = I)
    (hdegI : ∀ i ∈ I, 6 ≤ (R.filter (fun r => G.Adj i r)).card)
    {r₀ b₁ b₂ b₃ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hb1 : b₁ ∈ R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x)))
    (hb2 : b₂ ∈ R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x)))
    (hb3 : b₃ ∈ R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x)))
    (hne12 : b₁ ≠ b₂) (hne13 : b₁ ≠ b₃) :
    1 ≤ ((I.filter (fun i => G.Adj b₁ i)) ∩
      (I.filter (fun i => G.Adj b₂ i)) ∩
      (I.filter (fun i => G.Adj b₃ i))).card := by
  obtain ⟨_, _, _, _, hBdeg⟩ := m2k_kappa6_exact_rigid hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  obtain ⟨hX1, hY1⟩ := hBdeg b₁ hb1
  have hN1 : (I.filter (fun i => G.Adj b₁ i)).card = 7 := by
    have heq : I.filter (fun i => G.Adj b₁ i) =
        (X.filter (fun x => G.Adj b₁ x)) ∪ (Y.filter (fun y => G.Adj b₁ y)) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter]
      rw [← hXY_union, Finset.mem_union]; tauto
    have hd : Disjoint (X.filter (fun x => G.Adj b₁ x)) (Y.filter (fun y => G.Adj b₁ y)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjXY
    change (X.filter (fun x => G.Adj b₁ x)).card = 4 at hX1
    change (Y.filter (fun y => G.Adj b₁ y)).card = 3 at hY1
    rw [heq, Finset.card_union_of_disjoint hd, hX1, hY1]
  have h12 := m2k_kappa6_B_pair_inter_ge_4 hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI
    hr0R hX_adj hX_noY hb1 hb2 hne12
  have h13 := m2k_kappa6_B_pair_inter_ge_4 hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI
    hr0R hX_adj hX_noY hb1 hb3 hne13
  exact m2k_triple_inter_ge_one_of_pair (κ := 6) hN1 (by omega) (by omega)

end ProofGen.Conjecture199.GapEx1PrimeM2KBInter
