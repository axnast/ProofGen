import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KK4Rigid

/-!
# WOWII Conjecture 199 — Triple common-neighbour rigidity for `κ = 4` (Module #147)

Builds on Module #146 (`m2k_kappa4_deg_rigid`, `m2k_kappa4_B_pair_inter_ge_3`)
in the surviving `κ = 4, m = 8` configuration of corrected `(Gap-Ex1')`.

For any three distinct (in fact, any three) vertices `b₁, b₂, b₃ ∈ B`, each
`|N_I(b_i)| = 5` and every pair satisfies `|N_I(b_i) ∩ N_I(b_j)| ≥ 3`.  Then
the triple intersection is nonempty:

    1 ≤ |N_I(b₁) ∩ N_I(b₂) ∩ N_I(b₃)|.

Proof: `|N₁ ∩ N₂| ≤ |N₁ ∩ N₂ ∩ N₃| + |N₁ ∖ N₃|`, while
`|N₁ ∖ N₃| = |N₁| − |N₁ ∩ N₃| ≤ 5 − 3 = 2`; hence `3 ≤ t + 2`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KK4Triple

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KK4Rigid

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Triple common neighbour in `B` (`κ = 4`):** any three vertices of `B`
have at least one common neighbour in `I`. -/
theorem m2k_kappa4_B_triple_inter_ge_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {κ : ℕ} (hκ : κ = 4)
    {R I X Y : Finset V}
    (hconn : G.Connected) (htree : TreeLe G (κ + 2))
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hR_card : R.card = 2 * κ) (hX_card : X.card = κ + 1)
    (hY_card : Y.card = κ)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y) (hXY_union : X ∪ Y = I)
    (hdegI : ∀ i ∈ I, κ ≤ (R.filter (fun r => G.Adj i r)).card)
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
  classical
  subst hκ
  obtain ⟨_, hBdeg, _, _⟩ := m2k_kappa4_deg_rigid hconn htree hpart hI_indep
    (by omega) hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  let N1 := I.filter (fun i => G.Adj b₁ i)
  let N2 := I.filter (fun i => G.Adj b₂ i)
  let N3 := I.filter (fun i => G.Adj b₃ i)
  obtain ⟨hX1, hY1⟩ := hBdeg b₁ hb1
  obtain ⟨hX2, hY2⟩ := hBdeg b₂ hb2
  have hN1 : N1.card = 5 := by
    have heq : N1 = (X.filter (fun x => G.Adj b₁ x)) ∪
        (Y.filter (fun y => G.Adj b₁ y)) := by
      ext i; simp only [N1, Finset.mem_union, Finset.mem_filter]
      rw [← hXY_union, Finset.mem_union]; tauto
    have hd : Disjoint (X.filter (fun x => G.Adj b₁ x))
        (Y.filter (fun y => G.Adj b₁ y)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjXY
    change (X.filter (fun x => G.Adj b₁ x)).card = 3 at hX1
    change (Y.filter (fun y => G.Adj b₁ y)).card = 2 at hY1
    rw [heq, Finset.card_union_of_disjoint hd, hX1, hY1]
  have h12 := m2k_kappa4_B_pair_inter_ge_3 hconn htree hpart hI_indep
    (by omega) hX_card hY_card hXI hYI hdisjXY hXY_union hdegI
    hr0R hX_adj hX_noY hb1 hb2 hne12
  change 3 ≤ (N1 ∩ N2).card at h12
  have h13 := m2k_kappa4_B_pair_inter_ge_3 hconn htree hpart hI_indep
    (by omega) hX_card hY_card hXI hYI hdisjXY hXY_union hdegI
    hr0R hX_adj hX_noY hb1 hb3 hne13
  change 3 ≤ (N1 ∩ N3).card at h13
  have hsub : N1 ∩ N2 ⊆ (N1 ∩ N2 ∩ N3) ∪ (N1 \ N3) := by
    intro i hi
    rcases Finset.mem_inter.mp hi with ⟨hi1, hi2⟩
    by_cases hi3 : i ∈ N3
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hi1, hi2⟩, hi3⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi1, hi3⟩)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro i hiT hiS
    exact (Finset.mem_sdiff.mp hiS).2 (Finset.mem_inter.mp hiT).2)] at hle
  have hsdiff := Finset.card_sdiff_add_card_inter N1 N3
  change 1 ≤ (N1 ∩ N2 ∩ N3).card
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KK4Triple
