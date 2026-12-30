import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KK6Block

/-!
# WOWII Conjecture 199 — All-`κ` Miss-2 Blocker & `κ = 6` Miss-Set Partition (Module #160)

1. **`m2k_R0_miss2_no_B_ge_3_hit_both`** (universal, **ALL `κ ≥ 3`**):
   If `s ∈ R₀` has `|N_Y(s)| = κ - 2` and misses two distinct `y₀, y' ∈ Y`,
   then **NO** partial-`X` vertex `b ∈ B` with `|N_Y(b)| ≥ 3` can be adjacent
   to **both** `y₀` and `y'`!
   (Proof: `N_Y(b)` must share some `y₁ ∈ N_Y(s)` since `|N_Y(b)| ≥ 3 > 2`,
   while `|N_Y(s) ∩ N_Y(b)| ≤ |N_Y(b)| - 2`, so `|N_Y(s) \ N_Y(b)| ≥ κ - |N_Y(b)|`,
   giving `|N_X(b)| ≤ |N_Y(b)|` by `symdiff_le_kappa_of_adj_or_share` (#19),
   contradicting `degX_gt_degY_of_share_X` (#137)!)
2. **`m2k_kappa6_R0_miss_disjoint`**:
   In `κ = 6, m = 12`, for **ANY** distinct `s₁, s₂ ∈ R₀`, their 2-element
   miss-sets in `Y` are **disjoint**: `∀ y ∈ Y, ¬ G.Adj s₁ y → G.Adj s₂ y`!
   (So the three 2-element miss-sets partition `Y` into `2 + 2 + 2`, and every
   `y ∈ Y` has `deg_{R₀}(y) = 2` and `deg_B(y) = 4`!)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KK6Miss

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KBalance
open ProofGen.Conjecture199.GapEx1PrimeM2KFBR0
open ProofGen.Conjecture199.GapEx1PrimeM2KK6Block

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Universal all-`κ` miss-2 blocker theorem (Module #160):**
If `s ∈ R₀` has `|N_Y(s)| = κ - 2` and misses distinct `y₀, y' ∈ Y`, then NO
`b ∈ B` with `|N_Y(b)| ≥ 3` can be adjacent to both `y₀` and `y'`. -/
theorem m2k_R0_miss2_no_B_ge_3_hit_both {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (hκ3 : 3 ≤ κ)
    (htree : TreeLe G (κ + 2))
    {R I X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hX_card : X.card = κ + 1)
    (hY_card : Y.card = κ)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    (hXY_union : X ∪ Y = I)
    {r₀ s b y₀ y' : V} (hr0R : r₀ ∈ R) (hsR : s ∈ R) (hbR : b ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hs_noX : ∀ x ∈ X, ¬ G.Adj s x)
    (hs_deg : (Y.filter (fun y => G.Adj s y)).card = κ - 2)
    (hy0Y : y₀ ∈ Y) (hy'Y : y' ∈ Y) (hyne : y₀ ≠ y')
    (hno_sy0 : ¬ G.Adj s y₀) (hno_sy' : ¬ G.Adj s y')
    (hb_hitX : ∃ x ∈ X, G.Adj b x)
    (hb_degY : 3 ≤ (Y.filter (fun y => G.Adj b y)).card) :
    ¬ (G.Adj b y₀ ∧ G.Adj b y') := by
  rintro ⟨hby0, hby'⟩
  let NYs := Y.filter (fun y => G.Adj s y)
  let NYb := Y.filter (fun y => G.Adj b y)
  let NXb := X.filter (fun x => G.Adj b x)
  change NYs.card = κ - 2 at hs_deg
  change 3 ≤ NYb.card at hb_degY
  have hy0_NYb : y₀ ∈ NYb := Finset.mem_filter.mpr ⟨hy0Y, hby0⟩
  have hy'_NYb : y' ∈ NYb := Finset.mem_filter.mpr ⟨hy'Y, hby'⟩
  -- `NYs = (Y.erase y₀).erase y'`.
  have hY_er2_card : ((Y.erase y₀).erase y').card = κ - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyne.symm, hy'Y⟩),
        Finset.card_erase_of_mem hy0Y, hY_card]
    omega
  have hNYs_eq : NYs = (Y.erase y₀).erase y' :=
    Finset.eq_of_subset_of_card_le
      (fun z hz => Finset.mem_erase.mpr
        ⟨fun he => hno_sy' (he ▸ (Finset.mem_filter.mp hz).2),
         Finset.mem_erase.mpr
          ⟨fun he => hno_sy0 (he ▸ (Finset.mem_filter.mp hz).2),
           (Finset.mem_filter.mp hz).1⟩⟩)
      (by omega)
  -- `NYb \ {y₀, y'}` is nonempty and contained in `NYs`.
  have hNYb_er2_card : ((NYb.erase y₀).erase y').card = NYb.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyne.symm, hy'_NYb⟩),
        Finset.card_erase_of_mem hy0_NYb]
    omega
  obtain ⟨y₁, hy1_er2⟩ := Finset.card_pos.mp (by omega : 0 < ((NYb.erase y₀).erase y').card)
  have hy1_ney' : y₁ ≠ y' := (Finset.mem_erase.mp hy1_er2).1
  have hy1_ney0 : y₁ ≠ y₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy1_er2).2).1
  have hy1_NYb : y₁ ∈ NYb := (Finset.mem_erase.mp (Finset.mem_erase.mp hy1_er2).2).2
  have hy1Y : y₁ ∈ Y := (Finset.mem_filter.mp hy1_NYb).1
  have hy1b : G.Adj b y₁ := (Finset.mem_filter.mp hy1_NYb).2
  have hy1_NYs : y₁ ∈ NYs := hNYs_eq.symm ▸
    Finset.mem_erase.mpr ⟨hy1_ney', Finset.mem_erase.mpr ⟨hy1_ney0, hy1Y⟩⟩
  have hy1s : G.Adj s y₁ := (Finset.mem_filter.mp hy1_NYs).2
  have hne : b ≠ s := fun he => hno_sy0 (he ▸ hby0)
  let A₂ := NYs \ NYb
  have hdisjA : Disjoint NXb A₂ := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact Finset.disjoint_left.mp hdisjXY (Finset.mem_filter.mp hv1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv2).1).1
  have hsubI : NXb ∪ A₂ ⊆ I :=
    Finset.union_subset ((Finset.filter_subset _ _).trans hXI)
      ((Finset.sdiff_subset.trans (Finset.filter_subset _ _)).trans hYI)
  have hy1_not : y₁ ∉ NXb ∪ A₂ := by
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact Finset.disjoint_left.mp hdisjXY (Finset.mem_filter.mp h1).1 hy1Y
    · exact (Finset.mem_sdiff.mp h2).2 hy1_NYb
  have hle_k : NXb.card + A₂.card ≤ κ :=
    symdiff_le_kappa_of_adj_or_share htree hne
      (Or.inr ⟨y₁, hy1_not, hy1b, hy1s, hI_indep.mono (fun _ hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hYI hy1Y
        · exact hsubI hv')⟩)
      hdisjA
      (fun hm => (hpart b).mp (hsubI hm) hbR)
      (fun hm => (hpart s).mp (hsubI hm) hsR)
      (hI_indep.mono (fun _ hv => hsubI hv))
      (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun a ha => hs_noX a (Finset.mem_filter.mp ha).1)
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2)
      (fun a ha h => (Finset.mem_sdiff.mp ha).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1, h⟩))
  -- `NYs ∩ NYb ⊆ (NYb.erase y₀).erase y'`, so `|NYs ∩ NYb| ≤ |NYb| - 2`.
  have hinter_sub : NYs ∩ NYb ⊆ (NYb.erase y₀).erase y' := fun z hz =>
    Finset.mem_erase.mpr
      ⟨fun he => hno_sy' (he ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2),
       Finset.mem_erase.mpr
        ⟨fun he => hno_sy0 (he ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2),
         (Finset.mem_inter.mp hz).2⟩⟩
  have hinter_le : (NYs ∩ NYb).card ≤ NYb.card - 2 := by
    calc (NYs ∩ NYb).card ≤ ((NYb.erase y₀).erase y').card := Finset.card_le_card hinter_sub
      _ = NYb.card - 2 := hNYb_er2_card
  have hsdiff := Finset.card_sdiff_add_card_inter NYs NYb
  change A₂.card + (NYs ∩ NYb).card = NYs.card at hsdiff
  have hgt : NYb.card + 1 ≤ NXb.card :=
    degX_gt_degY_of_share_X htree hpart hI_indep hX_card hXI hYI hdisjXY hXY_union
      hr0R hbR hX_adj hX_noY hb_hitX
  omega

/-- **In `κ = 6, m = 12`, the miss-sets of distinct `s₁, s₂ ∈ R₀` are disjoint (Module #160):**
For every `y ∈ Y`, if `¬ G.Adj s₁ y`, then `G.Adj s₂ y`. -/
theorem m2k_kappa6_R0_miss_disjoint {G : SimpleGraph V} [DecidableRel G.Adj]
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
    {r₀ s₁ s₂ y₀ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hs1 : s₁ ∈ R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x))
    (hs2 : s₂ ∈ R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x))
    (hne : s₁ ≠ s₂)
    (hy0Y : y₀ ∈ Y) (hno1 : ¬ G.Adj s₁ y₀) :
    G.Adj s₂ y₀ := by
  let B  := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  obtain ⟨_, hR0_3, hB8, hYR0_eq, hBdeg⟩ := m2k_kappa6_exact_rigid hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  have hs1R : s₁ ∈ R := (Finset.mem_filter.mp hs1).1
  have hs1_noX : ∀ x ∈ X, ¬ G.Adj s₁ x := (Finset.mem_filter.mp hs1).2
  have hs1_deg : (Y.filter (fun y => G.Adj s₁ y)).card = 4 := hYR0_eq s₁ hs1
  -- Find the second vertex `y' ∈ Y` missed by `s₁`.
  have hmiss_card : (Y \ Y.filter (fun y => G.Adj s₁ y)).card = 2 := by
    have := Finset.card_sdiff_add_card_inter Y (Y.filter (fun y => G.Adj s₁ y))
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
    omega
  have hy0_miss : y₀ ∈ Y \ Y.filter (fun y => G.Adj s₁ y) :=
    Finset.mem_sdiff.mpr ⟨hy0Y, fun hm => hno1 (Finset.mem_filter.mp hm).2⟩
  have her_card : ((Y \ Y.filter (fun y => G.Adj s₁ y)).erase y₀).card = 1 := by
    rw [Finset.card_erase_of_mem hy0_miss, hmiss_card]
  obtain ⟨y', hy'_er⟩ := Finset.card_pos.mp (by omega : 0 < ((Y \ Y.filter (fun y => G.Adj s₁ y)).erase y₀).card)
  have hy'_ne : y₀ ≠ y' := (Finset.mem_erase.mp hy'_er).1.symm
  have hy'_miss := (Finset.mem_erase.mp hy'_er).2
  have hy'Y : y' ∈ Y := (Finset.mem_sdiff.mp hy'_miss).1
  have hno1' : ¬ G.Adj s₁ y' := fun h =>
    (Finset.mem_sdiff.mp hy'_miss).2 (Finset.mem_filter.mpr ⟨hy'Y, h⟩)
  -- The `B`-neighborhoods of `y₀` and `y'` are disjoint (by `m2k_R0_miss2_no_B_ge_3_hit_both`).
  let By0 := B.filter (fun b => G.Adj y₀ b)
  let By' := B.filter (fun b => G.Adj y' b)
  have hdisjBy : Disjoint By0 By' := by
    rw [Finset.disjoint_left]; intro b hb0 hb'
    have hbB : b ∈ B := (Finset.mem_filter.mp hb0).1
    exact m2k_R0_miss2_no_B_ge_3_hit_both (κ := 6) (by omega) htree hpart hI_indep
      hX_card hY_card hXI hYI hdisjXY hXY_union hr0R hs1R (Finset.mem_filter.mp hbB).1
      hX_adj hX_noY hs1_noX hs1_deg hy0Y hy'Y hy'_ne hno1 hno1'
      (Finset.mem_filter.mp hbB).2.1 (by rw [(hBdeg b hbB).2])
      ⟨(Finset.mem_filter.mp hb0).2.symm, (Finset.mem_filter.mp hb').2.symm⟩
  have hBy_sum_le : By0.card + By'.card ≤ 8 := by
    calc By0.card + By'.card = (By0 ∪ By').card := (Finset.card_union_of_disjoint hdisjBy).symm
      _ ≤ B.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
      _ = 8 := hB8
  -- For `y'`, `N_R(y') ⊆ By' ∪ R₀.erase s₁`, so `By'.card ≥ 4`.
  have hBy'_ge : 4 ≤ By'.card := by
    have hsub : R.filter (fun r => G.Adj y' r) ⊆ By' ∪ R₀.erase s₁ := by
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
          ⟨fun he => hno1' (he ▸ hy'r.symm), Finset.mem_filter.mpr ⟨hrR, hX⟩⟩)
    have hd := hdegI y' (hYI hy'Y)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have he : (R₀.erase s₁).card = 2 := by rw [Finset.card_erase_of_mem hs1, hR0_3]
    omega
  -- Suppose `¬ G.Adj s₂ y₀`. Then `N_R(y₀) ⊆ By0 ∪ (R₀.erase s₁).erase s₂`, so `By0.card ≥ 5`!
  by_contra hno2
  have hBy0_ge : 5 ≤ By0.card := by
    have hsub : R.filter (fun r => G.Adj y₀ r) ⊆ By0 ∪ (R₀.erase s₁).erase s₂ := by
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
          ⟨fun he => hno2 (he ▸ hy0r.symm),
           Finset.mem_erase.mpr
            ⟨fun he => hno1 (he ▸ hy0r.symm), Finset.mem_filter.mpr ⟨hrR, hX⟩⟩⟩)
    have hd := hdegI y₀ (hYI hy0Y)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have he : ((R₀.erase s₁).erase s₂).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hs2⟩),
          Finset.card_erase_of_mem hs1, hR0_3]
    omega
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KK6Miss
