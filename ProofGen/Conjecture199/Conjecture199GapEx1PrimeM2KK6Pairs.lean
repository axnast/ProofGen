import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KK6Miss

/-!
# WOWII Conjecture 199 — `κ = 6` Exact `Y`-Structure & `B`-Pair Intersection ≥ 4 (Module #161)

Builds on Modules #159 (`m2k_kappa6_exact_rigid`) and #160
(`m2k_kappa6_R0_miss_disjoint`) in the unique surviving `κ = 6, m = 12`
configuration (`|F| = 1, |R₀| = 3, |B| = 8`, `|X| = 7, |Y| = 6`):

1. **`m2k_kappa6_B_hits_exactly_one_of_miss2`**:
   For ANY `s ∈ R₀` missing distinct `y₀, y' ∈ Y` and ANY `b ∈ B`,
   **`G.Adj b y₀ ↔ ¬ G.Adj b y'`**!
   (Every `b ∈ B` chooses **literally one** vertex from each of the three
   2-element miss-sets `M(s₁), M(s₂), M(s₃)` — i.e. the `B–Y` incidence is a
   `3`-cube coloring!)
2. **`m2k_kappa6_B_pair_inter_ge_4`**:
   For ANY distinct `b₁, b₂ ∈ B`, **`4 ≤ |(N_I(b₁) ∩ N_I(b₂))|`**!
   (Since `|N_X(b₁)| = |N_X(b₂)| = 4` in `|X| = 7`, they share a neighbor in `X`,
   forcing `|N_I(b₁) Δ N_I(b₂)| ≤ 6` and hence `|N_I(b₁) ∩ N_I(b₂)| ≥ 4`.)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KK6Pairs

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KFBR0
open ProofGen.Conjecture199.GapEx1PrimeM2KK6Block
open ProofGen.Conjecture199.GapEx1PrimeM2KK6Miss

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact XOR on each miss-2 pair in `κ = 6, m = 12` (Module #161):**
For any `s ∈ R₀` missing distinct `y₀, y' ∈ Y` and any `b ∈ B`,
`G.Adj b y₀ ↔ ¬ G.Adj b y'`. -/
theorem m2k_kappa6_B_hits_exactly_one_of_miss2 {G : SimpleGraph V} [DecidableRel G.Adj]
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
    {r₀ s b y₀ y' : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hs : s ∈ R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x))
    (hb : b ∈ R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x)))
    (hy0Y : y₀ ∈ Y) (hy'Y : y' ∈ Y) (hyne : y₀ ≠ y')
    (hno0 : ¬ G.Adj s y₀) (hno' : ¬ G.Adj s y') :
    G.Adj b y₀ ↔ ¬ G.Adj b y' := by
  let B  := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  obtain ⟨_, hR0_3, hB8, hYR0_eq, hBdeg⟩ := m2k_kappa6_exact_rigid hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  have hsR : s ∈ R := (Finset.mem_filter.mp hs).1
  have hs_noX : ∀ x ∈ X, ¬ G.Adj s x := (Finset.mem_filter.mp hs).2
  have hs_deg : (Y.filter (fun y => G.Adj s y)).card = 4 := hYR0_eq s hs
  -- Disjointness of `By0` and `By'` (via `m2k_R0_miss2_no_B_ge_3_hit_both`).
  let By0 := B.filter (fun c => G.Adj y₀ c)
  let By' := B.filter (fun c => G.Adj y' c)
  have hdisjBy : Disjoint By0 By' := by
    rw [Finset.disjoint_left]; intro c hc0 hc'
    have hcB : c ∈ B := (Finset.mem_filter.mp hc0).1
    exact m2k_R0_miss2_no_B_ge_3_hit_both (κ := 6) (by omega) htree hpart hI_indep
      hX_card hY_card hXI hYI hdisjXY hXY_union hr0R hsR (Finset.mem_filter.mp hcB).1
      hX_adj hX_noY hs_noX hs_deg hy0Y hy'Y hyne hno0 hno'
      (Finset.mem_filter.mp hcB).2.1 (by rw [(hBdeg c hcB).2])
      ⟨(Finset.mem_filter.mp hc0).2.symm, (Finset.mem_filter.mp hc').2.symm⟩
  -- Wait: rewrite `hcB` cleanly.
  have hBy0_ge : 4 ≤ By0.card := by
    have hsub : R.filter (fun r => G.Adj y₀ r) ⊆ By0 ∪ R₀.erase s := by
      intro r hr; obtain ⟨hrR, hy0r⟩ := Finset.mem_filter.mp hr
      by_cases hX : ∃ x ∈ X, G.Adj r x
      · by_cases hall : ∀ x ∈ X, G.Adj r x
        · exact (m2k_full_X_no_Y htree hpart hI_indep hX_card hXI hYI hdisjXY
            hrR hall y₀ hy0Y hy0r.symm).elim
        · push Not at hall
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrR, hX, hall⟩, hy0r⟩)
      · push Not at hX
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨fun he => hno0 (he ▸ hy0r.symm), Finset.mem_filter.mpr ⟨hrR, hX⟩⟩)
    have hd := hdegI y₀ (hYI hy0Y)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have he : (R₀.erase s).card = 2 := by rw [Finset.card_erase_of_mem hs, hR0_3]
    omega
  have hBy'_ge : 4 ≤ By'.card := by
    have hsub : R.filter (fun r => G.Adj y' r) ⊆ By' ∪ R₀.erase s := by
      intro r hr; obtain ⟨hrR, hy'r⟩ := Finset.mem_filter.mp hr
      by_cases hX : ∃ x ∈ X, G.Adj r x
      · by_cases hall : ∀ x ∈ X, G.Adj r x
        · exact (m2k_full_X_no_Y htree hpart hI_indep hX_card hXI hYI hdisjXY
            hrR hall y' hy'Y hy'r.symm).elim
        · push Not at hall
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrR, hX, hall⟩, hy'r⟩)
      · push Not at hX
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨fun he => hno' (he ▸ hy'r.symm), Finset.mem_filter.mpr ⟨hrR, hX⟩⟩)
    have hd := hdegI y' (hYI hy'Y)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have he : (R₀.erase s).card = 2 := by rw [Finset.card_erase_of_mem hs, hR0_3]
    omega
  have hcov : By0 ∪ By' = B :=
    Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (by rw [Finset.card_union_of_disjoint hdisjBy, hB8]; omega)
  constructor
  · intro hb0 hb'
    exact Finset.disjoint_left.mp hdisjBy
      (Finset.mem_filter.mpr ⟨hb, hb0.symm⟩) (Finset.mem_filter.mpr ⟨hb, hb'.symm⟩)
  · intro hnot
    have hmem : b ∈ By0 ∪ By' := hcov.symm ▸ hb
    rcases Finset.mem_union.mp hmem with h0 | h'
    · exact (Finset.mem_filter.mp h0).2.symm
    · exact absurd (Finset.mem_filter.mp h').2.symm hnot

/-- **Any two distinct `b₁, b₂ ∈ B` share at least `4` neighbors in `I` (`κ = 6`) (Module #161).** -/
theorem m2k_kappa6_B_pair_inter_ge_4 {G : SimpleGraph V} [DecidableRel G.Adj]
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
    {r₀ b₁ b₂ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hb1 : b₁ ∈ R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x)))
    (hb2 : b₂ ∈ R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x)))
    (hne : b₁ ≠ b₂) :
    4 ≤ ((I.filter (fun i => G.Adj b₁ i)) ∩ (I.filter (fun i => G.Adj b₂ i))).card := by
  obtain ⟨_, _, _, _, hBdeg⟩ := m2k_kappa6_exact_rigid hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  obtain ⟨hX1, hY1⟩ := hBdeg b₁ hb1
  obtain ⟨hX2, hY2⟩ := hBdeg b₂ hb2
  let NX1 := X.filter (fun x => G.Adj b₁ x)
  let NX2 := X.filter (fun x => G.Adj b₂ x)
  change NX1.card = 4 at hX1
  change NX2.card = 4 at hX2
  have hshareX : (NX1 ∩ NX2).Nonempty := by
    have hunion : (NX1 ∪ NX2).card ≤ 7 :=
      (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))).trans hX_card.le
    have hadd := Finset.card_union_add_card_inter NX1 NX2
    exact Finset.card_pos.mp (by omega)
  obtain ⟨x0, hx0⟩ := hshareX
  have hx0X : x0 ∈ X := (Finset.mem_filter.mp (Finset.mem_inter.mp hx0).1).1
  have hx01 : G.Adj b₁ x0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx0).1).2
  have hx02 : G.Adj b₂ x0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx0).2).2
  let N1 := I.filter (fun i => G.Adj b₁ i)
  let N2 := I.filter (fun i => G.Adj b₂ i)
  have hN1_card : N1.card = 7 := by
    have heq : N1 = NX1 ∪ Y.filter (fun y => G.Adj b₁ y) := by
      ext i; simp only [N1, NX1, Finset.mem_union, Finset.mem_filter]
      rw [← hXY_union, Finset.mem_union]; tauto
    have hd : Disjoint NX1 (Y.filter (fun y => G.Adj b₁ y)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjXY
    rw [heq, Finset.card_union_of_disjoint hd, hX1, hY1]
  have hN2_card : N2.card = 7 := by
    have heq : N2 = NX2 ∪ Y.filter (fun y => G.Adj b₂ y) := by
      ext i; simp only [N2, NX2, Finset.mem_union, Finset.mem_filter]
      rw [← hXY_union, Finset.mem_union]; tauto
    have hd : Disjoint NX2 (Y.filter (fun y => G.Adj b₂ y)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjXY
    rw [heq, Finset.card_union_of_disjoint hd, hX2, hY2]
  let A₁ := N1 \ N2
  let A₂ := N2 \ N1
  have hdisjA : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hsubI : A₁ ∪ A₂ ⊆ I :=
    Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
      (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  have hx0_not : x0 ∉ A₁ ∪ A₂ := by
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr ⟨hXI hx0X, hx02⟩)
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨hXI hx0X, hx01⟩)
  have hbound : A₁.card + A₂.card ≤ 6 :=
    symdiff_le_kappa_of_adj_or_share htree hne
      (Or.inr ⟨x0, hx0_not, hx01, hx02, hI_indep.mono (fun _ hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hXI hx0X
        · exact hsubI hv')⟩)
      hdisjA
      (fun hm => (hpart b₁).mp (hsubI hm) (Finset.mem_filter.mp hb1).1)
      (fun hm => (hpart b₂).mp (hsubI hm) (Finset.mem_filter.mp hb2).1)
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
  change 4 ≤ (N1 ∩ N2).card
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KK6Pairs
