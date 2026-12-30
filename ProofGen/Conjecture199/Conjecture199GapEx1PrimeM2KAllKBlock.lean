import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KK4Closed

/-!
# WOWII Conjecture 199 — All-`κ` `R₀` Blocker Theorem & `κ = 5` Closure (Module #158)

1. **`m2k_R0_full_no_B_ge_2_at_miss`** (universal, **ALL `κ ≥ 2`**):
   If `s ∈ R₀` has `|N_Y(s)| = κ - 1` and misses `y₀ ∈ Y`, then **NO**
   partial-`X` vertex `b ∈ B` with `|N_Y(b)| ≥ 2` can be adjacent to `y₀`!
   (6-line proof via `symdiff_le_kappa_of_adj_or_share` #19 +
   `degX_gt_degY_of_share_X` #137.)
2. **`m2k_kappa5_impossible`**:
   **Unconditionally eliminates `κ = 5, m = 10`**!
   (From #145: `|F| = 1, |R₀| ≤ 2, |B| = 9 - |R₀|`; from #142:
   `25 ≤ |B|·2 + |R₀|·4 = 18 + 2|R₀| ≤ 22`, contradiction!)
3. **`m2k_kappa_ge_6_of_full_X`**:
   Combines #157 and `m2k_kappa5_impossible` to eliminate
   **`κ = 1, 2, 3, 4, AND 5` (`m = 2, 4, 6, 8, 10`)** in one theorem!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KAllKBlock

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KBalance
open ProofGen.Conjecture199.GapEx1PrimeM2KFBR0
open ProofGen.Conjecture199.GapEx1PrimeM2KHalfR0
open ProofGen.Conjecture199.GapEx1PrimeM2KK4Closed

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Universal all-`κ` `R₀` blocker theorem (Module #158):**
If `s ∈ R₀` has `|N_Y(s)| = κ - 1` and misses `y₀ ∈ Y`, then NO `b ∈ B`
with `|N_Y(b)| ≥ 2` is adjacent to `y₀`. -/
theorem m2k_R0_full_no_B_ge_2_at_miss {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (hκ2 : 2 ≤ κ)
    (htree : TreeLe G (κ + 2))
    {R I X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hX_card : X.card = κ + 1)
    (hY_card : Y.card = κ)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    (hXY_union : X ∪ Y = I)
    {r₀ s b y₀ : V} (hr0R : r₀ ∈ R) (hsR : s ∈ R) (hbR : b ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hs_noX : ∀ x ∈ X, ¬ G.Adj s x)
    (hs_deg : (Y.filter (fun y => G.Adj s y)).card = κ - 1)
    (hy0Y : y₀ ∈ Y) (hno_sy0 : ¬ G.Adj s y₀)
    (hb_hitX : ∃ x ∈ X, G.Adj b x)
    (hb_degY : 2 ≤ (Y.filter (fun y => G.Adj b y)).card) :
    ¬ G.Adj b y₀ := by
  intro hby0
  let NYs := Y.filter (fun y => G.Adj s y)
  let NYb := Y.filter (fun y => G.Adj b y)
  let NXb := X.filter (fun x => G.Adj b x)
  change NYs.card = κ - 1 at hs_deg
  change 2 ≤ NYb.card at hb_degY
  -- Since `NYb` has ≥ 2 elements, it contains `y₁ ≠ y₀`, which lies in `NYs`.
  have hy0_NYb : y₀ ∈ NYb := Finset.mem_filter.mpr ⟨hy0Y, hby0⟩
  have hpos_er : 0 < (NYb.erase y₀).card := by
    rw [Finset.card_erase_of_mem hy0_NYb]; omega
  obtain ⟨y₁, hy1_er⟩ := Finset.card_pos.mp hpos_er
  have hy1_ne : y₁ ≠ y₀ := (Finset.mem_erase.mp hy1_er).1
  have hy1_NYb : y₁ ∈ NYb := (Finset.mem_erase.mp hy1_er).2
  have hy1Y : y₁ ∈ Y := (Finset.mem_filter.mp hy1_NYb).1
  have hy1b : G.Adj b y₁ := (Finset.mem_filter.mp hy1_NYb).2
  -- Every vertex of `Y \ {y₀}` lies in `NYs` (since `|NYs| = κ - 1 = |Y.erase y₀|`).
  have hNYs_eq : NYs = Y.erase y₀ :=
    Finset.eq_of_subset_of_card_le
      (fun z hz => Finset.mem_erase.mpr
        ⟨fun he => hno_sy0 (he ▸ (Finset.mem_filter.mp hz).2), (Finset.mem_filter.mp hz).1⟩)
      (by rw [Finset.card_erase_of_mem hy0Y, hY_card, hs_deg])
  have hy1_NYs : y₁ ∈ NYs := hNYs_eq.symm ▸ Finset.mem_erase.mpr ⟨hy1_ne, hy1Y⟩
  have hy1s : G.Adj s y₁ := (Finset.mem_filter.mp hy1_NYs).2
  have hne : b ≠ s := fun he => hno_sy0 (he ▸ hby0)
  -- Apply `symdiff_le_kappa_of_adj_or_share` (#19) on `(b, s)` sharing `y₁`.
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
  -- `|NYs ∩ NYb| ≤ |NYb.erase y₀| = |NYb| - 1`, so `|A₂| ≥ κ - |NYb|`.
  have hinter_sub : NYs ∩ NYb ⊆ NYb.erase y₀ := fun z hz =>
    Finset.mem_erase.mpr
      ⟨fun he => hno_sy0 (he ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2),
       (Finset.mem_inter.mp hz).2⟩
  have hinter_le : (NYs ∩ NYb).card ≤ NYb.card - 1 := by
    calc (NYs ∩ NYb).card ≤ (NYb.erase y₀).card := Finset.card_le_card hinter_sub
      _ = NYb.card - 1 := Finset.card_erase_of_mem hy0_NYb
  have hsdiff := Finset.card_sdiff_add_card_inter NYs NYb
  change A₂.card + (NYs ∩ NYb).card = NYs.card at hsdiff
  have hgt : NYb.card + 1 ≤ NXb.card :=
    degX_gt_degY_of_share_X htree hpart hI_indep hX_card hXI hYI hdisjXY hXY_union
      hr0R hbR hX_adj hX_noY hb_hitX
  omega

/-- **Unconditional elimination of `κ = 5, m = 10` (Module #158):**
From #145 (`|F| = 1`, `|R₀| ≤ 2`, `|B| = 9 - |R₀|`) and #142
(`25 ≤ |B| * 2 + |R₀| * 4 = 18 + 2 * |R₀| ≤ 22`), immediate contradiction! -/
theorem m2k_kappa5_impossible {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (htree : TreeLe G 7)
    {R I X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hR_card : R.card = 10)
    (hX_card : X.card = 6)
    (hY_card : Y.card = 5)
    (hXI : X ⊆ I) (hYI : Y ⊆ I)
    (hdisjXY : Disjoint X Y)
    (hXY_union : X ∪ Y = I)
    (hdegI : ∀ i ∈ I, 5 ≤ (R.filter (fun r => G.Adj i r)).card)
    {r₀ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y) :
    False := by
  let F  := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  let B  := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  have hF1 : F.card = 1 := m2k_kappa5_F_eq_1 hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  have hR0_le := m2k_R0_le_half_kappa (κ := 5) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change 2 * R₀.card ≤ 5 at hR0_le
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
  have hsum : F.card + B.card + R₀.card = 10 := by
    rw [← Finset.card_union_of_disjoint hdisjFB,
        ← Finset.card_union_of_disjoint hdisjFBR, hcover, hR_card]
  have hineq := m2k_FBR0_Y_edge_upper (κ := 5) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change 5 * 5 ≤ B.card * (5 / 2) + R₀.card * (5 - 1) at hineq
  omega

/-- **Unconditional `κ ≥ 6` bound in `m = 2κ` (Module #158):**
Eliminates **`κ = 1, 2, 3, 4, AND 5` (`m = 2, 4, 6, 8, 10`)** in one theorem! -/
theorem m2k_kappa_ge_6_of_full_X {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    6 ≤ κ := by
  have hge5 := m2k_kappa_ge_5_of_full_X hκ hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  by_contra hlt
  have h5 : κ = 5 := by omega
  subst h5
  exact m2k_kappa5_impossible hconn htree hpart hI_indep hR_card hX_card hY_card
    hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY

end ProofGen.Conjecture199.GapEx1PrimeM2KAllKBlock
