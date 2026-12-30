import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KHalfR0

/-!
# WOWII Conjecture 199 — Exact `κ = 4` (`m = 8`) Degree Rigidity (Module #146)

Builds on Module #145 (`m2k_kappa4_exact_counts`: `|F| = 1, |R₀| = 2, |B| = 5`)
to prove that **every single vertex degree** in the surviving `κ = 4, m = 8`
configuration of corrected `(Gap-Ex1')` is **uniquely pinned**:

1. **`m2k_kappa4_deg_rigid`**:
   - `∀ r ∈ R₀, |N_Y(r)| = 3` (and `|N_X(r)| = 0`),
   - `∀ b ∈ B,  |N_X(b)| = 3 ∧ |N_Y(b)| = 2`,
   - `∀ x ∈ X,  |N_R(x)| = 4`,
   - `∀ y ∈ Y,  |N_R(y)| = 4`.
2. **`m2k_kappa4_B_pair_inter_ge_3`**:
   For ANY distinct `b₁, b₂ ∈ B`, **`3 ≤ (N_I(b₁) ∩ N_I(b₂)).card`**!
   (Since `|N_X(b₁)| = |N_X(b₂)| = 3` in `|X| = 5`, they share a neighbor in `X`,
   forcing `|N_I(b₁) Δ N_I(b₂)| ≤ 4` and hence `|N_I(b₁) ∩ N_I(b₂)| ≥ 3`.)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KK4Rigid

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KBalance
open ProofGen.Conjecture199.GapEx1PrimeM2KFBR0
open ProofGen.Conjecture199.GapEx1PrimeM2KHalf
open ProofGen.Conjecture199.GapEx1PrimeM2KHalfR0

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact degree rigidity for `κ = 4` (`m = 8`) (Module #146).** -/
theorem m2k_kappa4_deg_rigid {G : SimpleGraph V} [DecidableRel G.Adj]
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
    let B  := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
    let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
    (∀ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card = 3) ∧
    (∀ b ∈ B, (X.filter (fun x => G.Adj b x)).card = 3 ∧
              (Y.filter (fun y => G.Adj b y)).card = 2) ∧
    (∀ x ∈ X, (R.filter (fun r => G.Adj x r)).card = 4) ∧
    (∀ y ∈ Y, (R.filter (fun r => G.Adj y r)).card = 4) := by
  intro B R₀
  let F := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  obtain ⟨hF1, hR0_2, hB5⟩ := m2k_kappa4_exact_counts hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  have hF1' : F.card = 1 := hF1
  have hR0_2' : R₀.card = 2 := hR0_2
  have hB5' : B.card = 5 := hB5
  have hdisjFB : Disjoint F B := by
    rw [Finset.disjoint_left]; intro r hf hb
    obtain ⟨x, hxX, hno⟩ := (Finset.mem_filter.mp hb).2.2
    exact hno ((Finset.mem_filter.mp hf).2 x hxX)
  have hdisjFBR : Disjoint (F ∪ B) R₀ := by
    rw [Finset.disjoint_left]; intro r hfb hr0
    have hno := (Finset.mem_filter.mp hr0).2
    rcases Finset.mem_union.mp hfb with hf | hb
    · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      exact hno x0 hx0 ((Finset.mem_filter.mp hf).2 x0 hx0)
    · obtain ⟨x, hxX, hbx⟩ := (Finset.mem_filter.mp hb).2.1
      exact hno x hxX hbx
  have hcover : (F ∪ B) ∪ R₀ = R := by
    ext r; simp only [Finset.mem_union, F, B, R₀, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hrR
      by_cases hX : ∃ x ∈ X, G.Adj r x
      · by_cases hno : ∃ x ∈ X, ¬ G.Adj r x
        · exact Or.inl (Or.inr ⟨hrR, hX, hno⟩)
        · push Not at hno; exact Or.inl (Or.inl ⟨hrR, hno⟩)
      · push Not at hX; exact Or.inr ⟨hrR, hX⟩
  -- Pointwise upper bounds on `Y`-degrees: `0` on `F`, `≤ 2` on `B`, `≤ 3` on `R₀`.
  have hYB_le : ∀ b ∈ B, (Y.filter (fun y => G.Adj b y)).card ≤ 2 := fun b hb =>
    degY_le_half_kappa_of_share_X htree hpart hI_indep hX_card hXI hYI hdisjXY
      hXY_union hr0R (Finset.mem_filter.mp hb).1 hX_adj hX_noY
      (Finset.mem_filter.mp hb).2.1
  have hYR0_le : ∀ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card ≤ 3 := fun r hr =>
    m2k_degY_le_kappa_sub_one_of_disj_X (κ := 4) (by omega) hconn htree hpart hI_indep
      hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R
      (Finset.mem_filter.mp hr).1 hX_adj hX_noY (Finset.mem_filter.mp hr).2
  have hYF_0 : ∑ r ∈ F, (Y.filter (fun y => G.Adj r y)).card = 0 :=
    Finset.sum_eq_zero (fun f hf => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact m2k_full_X_no_Y htree hpart hI_indep hX_card hXI hYI hdisjXY
        (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
  have hY_tot : ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card =
      ∑ b ∈ B, (Y.filter (fun y => G.Adj b y)).card +
      ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card := by
    rw [← hcover, Finset.sum_union hdisjFBR, Finset.sum_union hdisjFB, hYF_0, zero_add]
  have hsumB_le : ∑ b ∈ B, (Y.filter (fun y => G.Adj b y)).card ≤ 10 := by
    calc ∑ b ∈ B, (Y.filter (fun y => G.Adj b y)).card
        ≤ ∑ _b ∈ B, 2 := Finset.sum_le_sum hYB_le
      _ = 10 := by simp [hB5']
  have hsumR0_le : ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card ≤ 6 := by
    calc ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card
        ≤ ∑ _r ∈ R₀, 3 := Finset.sum_le_sum hYR0_le
      _ = 6 := by simp [hR0_2']
  have hY_lo : 16 ≤ ∑ y ∈ Y, (R.filter (fun r => G.Adj y r)).card := by
    calc 16 = ∑ _y ∈ Y, 4 := by simp [hY_card]
      _ ≤ ∑ y ∈ Y, (R.filter (fun r => G.Adj y r)).card :=
          Finset.sum_le_sum (fun y hy => hdegI y (hYI hy))
  have hY_swap := sum_filter_adj_comm (G := G) Y R
  have hsumB_eq : ∑ b ∈ B, (Y.filter (fun y => G.Adj b y)).card = ∑ _b ∈ B, 2 := by
    simp only [Finset.sum_const, smul_eq_mul]; omega
  have hsumR0_eq : ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card = ∑ _r ∈ R₀, 3 := by
    simp only [Finset.sum_const, smul_eq_mul]; omega
  have hYB_eq : ∀ b ∈ B, (Y.filter (fun y => G.Adj b y)).card = 2 := fun b hb =>
    (Finset.sum_eq_sum_iff_of_le hYB_le).mp hsumB_eq b hb
  have hYR0_eq : ∀ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card = 3 := fun r hr =>
    (Finset.sum_eq_sum_iff_of_le hYR0_le).mp hsumR0_eq r hr
  -- Exact `X`-degrees on `B`: `3 ≤ |N_X(b)| ≤ 5 - 2 = 3`.
  have hXB_eq : ∀ b ∈ B, (X.filter (fun x => G.Adj b x)).card = 3 := by
    intro b hb
    have hgt := degX_gt_degY_of_share_X htree hpart hI_indep hX_card hXI hYI hdisjXY
      hXY_union hr0R (Finset.mem_filter.mp hb).1 hX_adj hX_noY
      (Finset.mem_filter.mp hb).2.1
    have hY2 := hYB_eq b hb
    let NX := X.filter (fun x => G.Adj b x)
    let NY := Y.filter (fun y => G.Adj b y)
    have hdisjN : Disjoint NX NY :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjXY
    have hsubI : NX ∪ NY ⊆ I :=
      Finset.union_subset ((Finset.filter_subset _ _).trans hXI)
        ((Finset.filter_subset _ _).trans hYI)
    have hle5 := card_indep_nbrs_le_of_tree_le htree
      (fun hm => (hpart b).mp (hsubI hm) (Finset.mem_filter.mp hb).1)
      (hI_indep.mono (fun _ hv => hsubI hv))
      (fun a ha => by
        rcases Finset.mem_union.mp ha with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · exact (Finset.mem_filter.mp h2).2)
    rw [Finset.card_union_of_disjoint hdisjN] at hle5
    change NX.card = 3
    change NY.card = 2 at hY2
    change NY.card + 1 ≤ NX.card at hgt
    omega
  -- Exact `R`-degrees on `X` and `Y`.
  have hX_sum_eq : ∑ x ∈ X, (R.filter (fun r => G.Adj x r)).card = ∑ _x ∈ X, 4 := by
    have hsw := sum_filter_adj_comm (G := G) X R
    have hX0 : ∑ r ∈ R₀, (X.filter (fun x => G.Adj r x)).card = 0 :=
      Finset.sum_eq_zero (fun r hr => by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact (Finset.mem_filter.mp hr).2)
    have hXF : ∑ r ∈ F, (X.filter (fun x => G.Adj r x)).card ≤ 5 := by
      calc ∑ r ∈ F, (X.filter (fun x => G.Adj r x)).card
          ≤ ∑ _r ∈ F, 5 := Finset.sum_le_sum (fun _ _ =>
              (Finset.card_filter_le X _).trans hX_card.le)
        _ = 5 := by simp [hF1']
    have hXB : ∑ b ∈ B, (X.filter (fun x => G.Adj b x)).card = 15 := by
      calc ∑ b ∈ B, (X.filter (fun x => G.Adj b x)).card
          = ∑ _b ∈ B, 3 := Finset.sum_congr rfl hXB_eq
        _ = 15 := by simp [hB5']
    have htotX : ∑ r ∈ R, (X.filter (fun x => G.Adj r x)).card ≤ 20 := by
      rw [← hcover, Finset.sum_union hdisjFBR, Finset.sum_union hdisjFB, hX0, add_zero]
      omega
    have hloX : 20 ≤ ∑ x ∈ X, (R.filter (fun r => G.Adj x r)).card := by
      calc 20 = ∑ _x ∈ X, 4 := by simp [hX_card]
        _ ≤ ∑ x ∈ X, (R.filter (fun r => G.Adj x r)).card :=
            Finset.sum_le_sum (fun x hx => hdegI x (hXI hx))
    simp only [Finset.sum_const, smul_eq_mul, hX_card]; omega
  have hY_sum_eq : ∑ y ∈ Y, (R.filter (fun r => G.Adj y r)).card = ∑ _y ∈ Y, 4 := by
    simp only [Finset.sum_const, smul_eq_mul, hY_card]; omega
  have hdegX_eq : ∀ x ∈ X, (R.filter (fun r => G.Adj x r)).card = 4 := fun x hx =>
    ((Finset.sum_eq_sum_iff_of_le (fun x hx => hdegI x (hXI hx))).mp hX_sum_eq.symm x hx).symm
  have hdegY_eq : ∀ y ∈ Y, (R.filter (fun r => G.Adj y r)).card = 4 := fun y hy =>
    ((Finset.sum_eq_sum_iff_of_le (fun y hy => hdegI y (hYI hy))).mp hY_sum_eq.symm y hy).symm
  exact ⟨hYR0_eq, fun b hb => ⟨hXB_eq b hb, hYB_eq b hb⟩, hdegX_eq, hdegY_eq⟩

/-- **Any two distinct `b₁, b₂ ∈ B` share at least `3` neighbors in `I` (`κ = 4`) (Module #146).** -/
theorem m2k_kappa4_B_pair_inter_ge_3 {G : SimpleGraph V} [DecidableRel G.Adj]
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
    {r₀ b₁ b₂ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hb1 : b₁ ∈ R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x)))
    (hb2 : b₂ ∈ R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x)))
    (hne : b₁ ≠ b₂) :
    3 ≤ ((I.filter (fun i => G.Adj b₁ i)) ∩ (I.filter (fun i => G.Adj b₂ i))).card := by
  obtain ⟨_, hBdeg, _, _⟩ := m2k_kappa4_deg_rigid hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  obtain ⟨hX1, hY1⟩ := hBdeg b₁ hb1
  obtain ⟨hX2, hY2⟩ := hBdeg b₂ hb2
  let NX1 := X.filter (fun x => G.Adj b₁ x)
  let NX2 := X.filter (fun x => G.Adj b₂ x)
  change NX1.card = 3 at hX1
  change NX2.card = 3 at hX2
  have hshareX : (NX1 ∩ NX2).Nonempty := by
    have hunion : (NX1 ∪ NX2).card ≤ 5 :=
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
  have hN1_card : N1.card = 5 := by
    have heq : N1 = NX1 ∪ Y.filter (fun y => G.Adj b₁ y) := by
      ext i; simp only [N1, NX1, Finset.mem_union, Finset.mem_filter]
      rw [← hXY_union, Finset.mem_union]; tauto
    have hd : Disjoint NX1 (Y.filter (fun y => G.Adj b₁ y)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjXY
    rw [heq, Finset.card_union_of_disjoint hd, hX1, hY1]
  have hN2_card : N2.card = 5 := by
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
  have hbound : A₁.card + A₂.card ≤ 4 :=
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
  change 3 ≤ (N1 ∩ N2).card
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KK4Rigid
