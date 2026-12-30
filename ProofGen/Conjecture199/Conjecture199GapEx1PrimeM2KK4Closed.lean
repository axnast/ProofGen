import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KK4Rigid

/-!
# WOWII Conjecture 199 — Unconditional Elimination of `κ = 4, m = 8` (Module #157)

**Closes the entire `κ = 4, m = 8` tight case of corrected `(Gap-Ex1')`** with
a full-`X` vertex `r₀ ∈ R` (`|X| = 5, |Y| = 4, |R| = 8, δ_I ≥ 4, TreeLe G 6`)!

Proof (zero casework, zero `decide`):
1. Module #145 gives `|F| = 1`, `|R₀| = 2`, `|B| = 5`.
2. Module #146 gives `|N_Y(s)| = 3` (`∀ s ∈ R₀`), `|N_X(b)| = 3 ∧ |N_Y(b)| = 2`
   (`∀ b ∈ B`), and `|N_R(y)| = 4` (`∀ y ∈ Y`).
3. Pick any `s₁ ∈ R₀`. Since `|N_Y(s₁)| = 3 < 4 = |Y|`, pick `y₀ ∈ Y` with
   `¬ G.Adj s₁ y₀`.
4. For any `b ∈ B`, if `G.Adj b y₀`, then `|N_Y(s₁) ∩ N_Y(b)| ≤ 1`, so:
   - `(N_Y(s₁) ∩ N_Y(b)).Nonempty` (since `3 + 2 = 5 > 4 = |Y|`), and
   - `|N_Y(s₁) \ N_Y(b)| ≥ 3 - 1 = 2`,
   giving `|N_X(b)| + |N_Y(s₁) \ N_Y(b)| ≥ 3 + 2 = 5 > 4`, contradicting
   `symdiff_le_kappa_of_adj_or_share` (#19)!
5. Hence `N_R(y₀) ⊆ R₀.erase s₁`, so `|N_R(y₀)| ≤ 1 < 4 = |N_R(y₀)|`, **contradiction!**

Corollary **`m2k_kappa_ge_5_of_full_X`**: combines #139 (`κ ≥ 4`) and #157
(`κ ≠ 4`) to eliminate **`κ = 1, 2, 3, AND 4` (`m = 2, 4, 6, 8`)** unconditionally!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KK4Closed

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KFBR0
open ProofGen.Conjecture199.GapEx1PrimeM2KHalf
open ProofGen.Conjecture199.GapEx1PrimeM2KHalfR0
open ProofGen.Conjecture199.GapEx1PrimeM2KR0NoAdj
open ProofGen.Conjecture199.GapEx1PrimeM2KK4Rigid

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unconditional elimination of `κ = 4, m = 8` (Module #157).** -/
theorem m2k_kappa4_impossible {G : SimpleGraph V} [DecidableRel G.Adj]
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
    False := by
  let F  := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  let B  := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  obtain ⟨_, hR0_2, _⟩ := m2k_kappa4_exact_counts hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  obtain ⟨hYR0_eq, hBdeg, _, hdegY_eq⟩ := m2k_kappa4_deg_rigid hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change R₀.card = 2 at hR0_2
  obtain ⟨s₁, hs1⟩ := Finset.card_pos.mp (by omega : 0 < R₀.card)
  have hs1R : s₁ ∈ R := (Finset.mem_filter.mp hs1).1
  have hs1_noX : ∀ x ∈ X, ¬ G.Adj s₁ x := (Finset.mem_filter.mp hs1).2
  have hNYs1_card : (Y.filter (fun y => G.Adj s₁ y)).card = 3 := hYR0_eq s₁ hs1
  -- Pick `y₀ ∈ Y` NOT adjacent to `s₁`.
  have hlt : (Y.filter (fun y => G.Adj s₁ y)).card < Y.card := by omega
  obtain ⟨y₀, hy0Y, hy0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hno_s1_y0 : ¬ G.Adj s₁ y₀ := fun h => hy0_not (Finset.mem_filter.mpr ⟨hy0Y, h⟩)
  -- Claim: NO `b ∈ B` is adjacent to `y₀`.
  have hno_B_y0 : ∀ b ∈ B, ¬ G.Adj b y₀ := by
    intro b hb hby0
    have hbR : b ∈ R := (Finset.mem_filter.mp hb).1
    obtain ⟨hXb, hYb⟩ := hBdeg b hb
    let NYs := Y.filter (fun y => G.Adj s₁ y)
    let NYb := Y.filter (fun y => G.Adj b y)
    change NYs.card = 3 at hNYs1_card
    change NYb.card = 2 at hYb
    -- `NYs` and `NYb` share a vertex `y₁ ∈ Y` (since `3 + 2 = 5 > 4 = |Y|`).
    have hshare : (NYs ∩ NYb).Nonempty := by
      have hun : (NYs ∪ NYb).card ≤ 4 :=
        (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))).trans hY_card.le
      have hadd := Finset.card_union_add_card_inter NYs NYb
      exact Finset.card_pos.mp (by omega)
    obtain ⟨y₁, hy₁⟩ := hshare
    have hy1Y : y₁ ∈ Y := (Finset.mem_filter.mp (Finset.mem_inter.mp hy₁).1).1
    have hy1s : G.Adj s₁ y₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy₁).1).2
    have hy1b : G.Adj b y₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy₁).2).2
    have hne : b ≠ s₁ := fun he => hno_s1_y0 (he ▸ hby0)
    -- Apply `m2k_degY_R0_le_of_adj_or_share_R1` (#141):
    -- `|NYs| + |NXb| ≤ 4 + |NYb|` is tight, so sharpen directly via `symdiff_le_kappa_of_adj_or_share`:
    let A₁ := X.filter (fun x => G.Adj b x)
    let A₂ := NYs \ NYb
    have hdisjA : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact Finset.disjoint_left.mp hdisjXY
        (Finset.mem_filter.mp hv1).1
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv2).1).1
    have hsubI : A₁ ∪ A₂ ⊆ I :=
      Finset.union_subset ((Finset.filter_subset _ _).trans hXI)
        ((Finset.sdiff_subset.trans (Finset.filter_subset _ _)).trans hYI)
    have hy1_not : y₁ ∉ A₁ ∪ A₂ := by
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact Finset.disjoint_left.mp hdisjXY (Finset.mem_filter.mp h1).1 hy1Y
      · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨hy1Y, hy1b⟩)
    have hle4 : A₁.card + A₂.card ≤ 4 :=
      symdiff_le_kappa_of_adj_or_share htree hne
        (Or.inr ⟨y₁, hy1_not, hy1b, hy1s, hI_indep.mono (fun _ hv => by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hYI hy1Y
          · exact hsubI hv')⟩)
        hdisjA
        (fun hm => (hpart b).mp (hsubI hm) hbR)
        (fun hm => (hpart s₁).mp (hsubI hm) hs1R)
        (hI_indep.mono (fun _ hv => hsubI hv))
        (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun a ha => hs1_noX a (Finset.mem_filter.mp ha).1)
        (fun a ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2)
        (fun a ha h => (Finset.mem_sdiff.mp ha).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1, h⟩))
    -- Since `y₀ ∈ NYb \ NYs`, `|NYs ∩ NYb| ≤ |NYb.erase y₀| = 1`, so `|A₂| ≥ 2`!
    have hy0_NYb : y₀ ∈ NYb := Finset.mem_filter.mpr ⟨hy0Y, hby0⟩
    have hinter_sub : NYs ∩ NYb ⊆ NYb.erase y₀ := by
      intro z hz
      exact Finset.mem_erase.mpr
        ⟨fun he => hno_s1_y0 (he ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2),
         (Finset.mem_inter.mp hz).2⟩
    have hinter_le : (NYs ∩ NYb).card ≤ 1 := by
      calc (NYs ∩ NYb).card ≤ (NYb.erase y₀).card := Finset.card_le_card hinter_sub
        _ = NYb.card - 1 := Finset.card_erase_of_mem hy0_NYb
        _ = 1 := by omega
    have hsdiff := Finset.card_sdiff_add_card_inter NYs NYb
    change A₂.card + (NYs ∩ NYb).card = NYs.card at hsdiff
    change A₁.card = 3 at hXb
    omega
  -- Hence every neighbor of `y₀` in `R` lies in `R₀.erase s₁`, which has size `1 < 4`!
  have hsub_R0 : R.filter (fun r => G.Adj y₀ r) ⊆ R₀.erase s₁ := by
    intro r hr
    obtain ⟨hrR, hy0r⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_erase.mpr ⟨fun he => hno_s1_y0 (he ▸ hy0r.symm), ?_⟩
    refine Finset.mem_filter.mpr ⟨hrR, ?_⟩
    by_contra hhasX
    push Not at hhasX
    by_cases hallX : ∀ x ∈ X, G.Adj r x
    · exact m2k_full_X_no_Y htree hpart hI_indep hX_card hXI hYI hdisjXY hrR hallX y₀ hy0Y hy0r.symm
    · push Not at hallX
      exact hno_B_y0 r (Finset.mem_filter.mpr ⟨hrR, hhasX, hallX⟩) hy0r.symm
  have hle1 : (R.filter (fun r => G.Adj y₀ r)).card ≤ 1 := by
    calc (R.filter (fun r => G.Adj y₀ r)).card ≤ (R₀.erase s₁).card := Finset.card_le_card hsub_R0
      _ = R₀.card - 1 := Finset.card_erase_of_mem hs1
      _ = 1 := by omega
  have heq4 := hdegY_eq y₀ hy0Y
  omega

/-- **Unconditional `κ ≥ 5` bound in `m = 2κ` (Module #157):**
Combines #139 (`κ ≥ 4`) and `m2k_kappa4_impossible` (`κ ≠ 4`) to eliminate
**`κ = 1, 2, 3, AND 4` (`m = 2, 4, 6, 8`)** in one theorem! -/
theorem m2k_kappa_ge_5_of_full_X {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    5 ≤ κ := by
  have hge4 := m2k_kappa_ge_4_of_full_X hκ hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  by_contra hlt
  have h4 : κ = 4 := by omega
  subst h4
  exact m2k_kappa4_impossible hconn htree hpart hI_indep hR_card hX_card hY_card
    hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY

end ProofGen.Conjecture199.GapEx1PrimeM2KK4Closed
