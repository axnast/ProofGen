import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KAllKBlock

/-!
# WOWII Conjecture 199 — All-`κ` `R₀`-Full Deficit Bound & `κ = 6` Rigidity (Module #159)

Applies Module #158's universal blocker `m2k_R0_full_no_B_ge_2_at_miss` to
derive a **universal deficit bound** on `e(Y, R)` for **ALL `κ ≥ 4`**:

1. **`m2k_R0_full_forces_low_B_count`**:
   If some `s ∈ R₀` has `|N_Y(s)| = κ - 1`, then the vertex `y₀ ∈ Y` missed by
   `s` has at most `|R₀| - 1` neighbors in `R₀` and zero in `F`, so it forces
   at least **`κ + 1 - |R₀|`** vertices of `B` to have **`|N_Y(b)| ≤ 1`**!
2. **`m2k_R0_full_Y_edge_deficit`**:
   Each such low-`Y` vertex loses `(κ / 2 - 1)` relative to the cap `κ / 2`, so:
   `κ² + (κ + 1 - |R₀|) * (κ / 2 - 1) ≤ |B| * (κ / 2) + |R₀| * (κ - 1)`.
3. **`m2k_kappa6_no_R0_deg5`**:
   In `κ = 6, m = 12`, **NO** `s ∈ R₀` can have `|N_Y(s)| = 5`!
4. **`m2k_kappa6_exact_rigid`**:
   In `κ = 6, m = 12`, forces **`|F| = 1, |R₀| = 3, |B| = 8`**,
   **`∀ s ∈ R₀, |N_Y(s)| = 4`**, and **`∀ b ∈ B, |N_X(b)| = 4 ∧ |N_Y(b)| = 3`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KK6Block

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KBalance
open ProofGen.Conjecture199.GapEx1PrimeM2KFBR0
open ProofGen.Conjecture199.GapEx1PrimeM2KFltR0
open ProofGen.Conjecture199.GapEx1PrimeM2KHalf
open ProofGen.Conjecture199.GapEx1PrimeM2KHalfR0
open ProofGen.Conjecture199.GapEx1PrimeM2KAllKBlock

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_FBR0_eq {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    {R X : Finset V} (hR_card : R.card = 2 * κ) (hXne : X.Nonempty) :
    (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card +
    (R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))).card +
    (R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)).card = 2 * κ := by
  let F := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  let B := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  have hdisjFB : Disjoint F B := by
    rw [Finset.disjoint_left]; intro r hf hb
    obtain ⟨x, hxX, hno⟩ := (Finset.mem_filter.mp hb).2.2
    exact hno ((Finset.mem_filter.mp hf).2 x hxX)
  have hdisjFBR : Disjoint (F ∪ B) R₀ := by
    rw [Finset.disjoint_left]; intro r hfb hr0
    have hno := (Finset.mem_filter.mp hr0).2
    rcases Finset.mem_union.mp hfb with hf | hb
    · obtain ⟨x0, hx0⟩ := hXne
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
  calc F.card + B.card + R₀.card
      = (F ∪ B).card + R₀.card := by rw [Finset.card_union_of_disjoint hdisjFB]
    _ = ((F ∪ B) ∪ R₀).card := by rw [Finset.card_union_of_disjoint hdisjFBR]
    _ = R.card := by rw [hcover]
    _ = 2 * κ := hR_card

/-- **Universal `R₀`-full deficit inequality (Module #159):**
If some `s ∈ R₀` has `|N_Y(s)| = κ - 1`, then
`κ² + (κ + 1 - |R₀|) * (κ / 2 - 1) ≤ |B| * (κ / 2) + |R₀| * (κ - 1)`. -/
theorem m2k_R0_full_Y_edge_deficit {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (hκ2 : 2 ≤ κ)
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
    {r₀ s : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hs : s ∈ R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x))
    (hs_deg : (Y.filter (fun y => G.Adj s y)).card = κ - 1) :
    let B  := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
    let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
    κ * κ + (κ + 1 - R₀.card) * (κ / 2 - 1) ≤ B.card * (κ / 2) + R₀.card * (κ - 1) := by
  intro B R₀
  let F := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  have hsR : s ∈ R := (Finset.mem_filter.mp hs).1
  have hs_noX : ∀ x ∈ X, ¬ G.Adj s x := (Finset.mem_filter.mp hs).2
  -- Pick `y₀ ∈ Y` missed by `s`.
  have hlt : (Y.filter (fun y => G.Adj s y)).card < Y.card := by omega
  obtain ⟨y₀, hy0Y, hy0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hno_sy0 : ¬ G.Adj s y₀ := fun h => hy0_not (Finset.mem_filter.mpr ⟨hy0Y, h⟩)
  -- Let `B_low = {b ∈ B | |N_Y(b)| ≤ 1}`. Every neighbor of `y₀` in `B` lies in `B_low`.
  let Blow := B.filter (fun b => (Y.filter (fun y => G.Adj b y)).card ≤ 1)
  have hsub_nbr : R.filter (fun r => G.Adj y₀ r) ⊆ Blow ∪ R₀.erase s := by
    intro r hr
    obtain ⟨hrR, hy0r⟩ := Finset.mem_filter.mp hr
    by_cases hX : ∃ x ∈ X, G.Adj r x
    · by_cases hall : ∀ x ∈ X, G.Adj r x
      · exact (m2k_full_X_no_Y htree hpart hI_indep hX_card hXI hYI hdisjXY
          hrR hall y₀ hy0Y hy0r.symm).elim
      · push Not at hall
        have hrB : r ∈ B := Finset.mem_filter.mpr ⟨hrR, hX, hall⟩
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrB, ?_⟩)
        by_contra hge2
        exact m2k_R0_full_no_B_ge_2_at_miss hκ2 htree hpart hI_indep hX_card hY_card
          hXI hYI hdisjXY hXY_union hr0R hsR hrR hX_adj hX_noY hs_noX hs_deg
          hy0Y hno_sy0 hX (by omega) hy0r.symm
    · push Not at hX
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr
        ⟨fun he => hno_sy0 (he ▸ hy0r.symm), Finset.mem_filter.mpr ⟨hrR, hX⟩⟩)
  have hBlow_ge : κ + 1 - R₀.card ≤ Blow.card := by
    have hd := hdegI y₀ (hYI hy0Y)
    have hle := (Finset.card_le_card hsub_nbr).trans (Finset.card_union_le _ _)
    have he : (R₀.erase s).card = R₀.card - 1 := Finset.card_erase_of_mem hs
    have hpos : 1 ≤ R₀.card := Finset.card_pos.mpr ⟨s, hs⟩
    omega
  -- Sum `Y`-degrees over `B = Blow ⊔ (B \ Blow)`.
  have hB_sum : ∑ b ∈ B, (Y.filter (fun y => G.Adj b y)).card + Blow.card * (κ / 2 - 1) ≤
      B.card * (κ / 2) := by
    have hsub : Blow ⊆ B := Finset.filter_subset _ _
    have hsp := Finset.sum_sdiff hsub (f := fun b => (Y.filter (fun y => G.Adj b y)).card)
    have h1 : ∑ b ∈ Blow, (Y.filter (fun y => G.Adj b y)).card ≤ Blow.card * 1 := by
      calc ∑ b ∈ Blow, (Y.filter (fun y => G.Adj b y)).card
          ≤ ∑ _b ∈ Blow, 1 := Finset.sum_le_sum (fun b hb => (Finset.mem_filter.mp hb).2)
        _ = Blow.card * 1 := by simp
    have h2 : ∑ b ∈ B \ Blow, (Y.filter (fun y => G.Adj b y)).card ≤ (B \ Blow).card * (κ / 2) := by
      calc ∑ b ∈ B \ Blow, (Y.filter (fun y => G.Adj b y)).card
          ≤ ∑ _b ∈ B \ Blow, (κ / 2) := Finset.sum_le_sum (fun b hb =>
              degY_le_half_kappa_of_share_X htree hpart hI_indep hX_card hXI hYI hdisjXY
                hXY_union hr0R (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1 hX_adj hX_noY
                (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2.1)
        _ = (B \ Blow).card * (κ / 2) := by simp
    have hcard_sp := Finset.card_sdiff_add_card_eq_card hsub
    have hmul : Blow.card * 1 + Blow.card * (κ / 2 - 1) ≤ Blow.card * (κ / 2) := by
      have : 1 + (κ / 2 - 1) ≤ κ / 2 := by omega
      calc Blow.card * 1 + Blow.card * (κ / 2 - 1)
          = Blow.card * (1 + (κ / 2 - 1)) := (Nat.mul_add _ _ _).symm
        _ ≤ Blow.card * (κ / 2) := Nat.mul_le_mul_left _ this
    calc ∑ b ∈ B, (Y.filter (fun y => G.Adj b y)).card + Blow.card * (κ / 2 - 1)
        = (∑ b ∈ B \ Blow, (Y.filter (fun y => G.Adj b y)).card +
           ∑ b ∈ Blow, (Y.filter (fun y => G.Adj b y)).card) + Blow.card * (κ / 2 - 1) := by
            rw [hsp]
      _ ≤ (B \ Blow).card * (κ / 2) + (Blow.card * 1 + Blow.card * (κ / 2 - 1)) := by omega
      _ ≤ (B \ Blow).card * (κ / 2) + Blow.card * (κ / 2) := Nat.add_le_add_left hmul _
      _ = ((B \ Blow).card + Blow.card) * (κ / 2) := (Nat.add_mul _ _ _).symm
      _ = B.card * (κ / 2) := by rw [hcard_sp]
  have hR0_sum : ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card ≤ R₀.card * (κ - 1) := by
    calc ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card
        ≤ ∑ _r ∈ R₀, (κ - 1) := Finset.sum_le_sum (fun r hr =>
            m2k_degY_le_kappa_sub_one_of_disj_X (by omega) hconn htree hpart hI_indep
              hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R
              (Finset.mem_filter.mp hr).1 hX_adj hX_noY (Finset.mem_filter.mp hr).2)
      _ = R₀.card * (κ - 1) := by simp
  have hF_sum : ∑ r ∈ F, (Y.filter (fun y => G.Adj r y)).card = 0 :=
    Finset.sum_eq_zero (fun f hf => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact m2k_full_X_no_Y htree hpart hI_indep hX_card hXI hYI hdisjXY
        (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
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
  have hY_tot : ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card =
      ∑ b ∈ B, (Y.filter (fun y => G.Adj b y)).card +
      ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card := by
    rw [← hcover, Finset.sum_union hdisjFBR, Finset.sum_union hdisjFB, hF_sum, zero_add]
  have hY_lo : κ * κ ≤ ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card := by
    rw [← sum_filter_adj_comm (G := G) Y R]
    calc κ * κ = ∑ _y ∈ Y, κ := by simp [hY_card]
      _ ≤ ∑ y ∈ Y, (R.filter (fun r => G.Adj y r)).card :=
          Finset.sum_le_sum (fun y hy => hdegI y (hYI hy))
  have hdef : (κ + 1 - R₀.card) * (κ / 2 - 1) ≤ Blow.card * (κ / 2 - 1) :=
    Nat.mul_le_mul_right _ hBlow_ge
  omega

/-- **In `κ = 6, m = 12`, NO `s ∈ R₀` can have `|N_Y(s)| = 5` (Module #159).** -/
theorem m2k_kappa6_no_R0_deg5 {G : SimpleGraph V} [DecidableRel G.Adj]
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
    {r₀ s : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y)
    (hs : s ∈ R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)) :
    (Y.filter (fun y => G.Adj s y)).card ≤ 4 := by
  let F := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  let B := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  have hle5 := m2k_degY_le_kappa_sub_one_of_disj_X (κ := 6) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R
    (Finset.mem_filter.mp hs).1 hX_adj hX_noY (Finset.mem_filter.mp hs).2
  by_contra hgt
  have heq5 : (Y.filter (fun y => G.Adj s y)).card = 5 := by omega
  have hdef := m2k_R0_full_Y_edge_deficit (κ := 6) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY hs heq5
  change 6 * 6 + (6 + 1 - R₀.card) * (6 / 2 - 1) ≤ B.card * (6 / 2) + R₀.card * (6 - 1) at hdef
  have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨hr0R, hX_adj⟩⟩
  have hR0_le := m2k_R0_le_half_kappa (κ := 6) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change 2 * R₀.card ≤ 6 at hR0_le
  have hR0_ge : 2 ≤ R₀.card := m2k_R0_ge_two_all_k (κ := 6) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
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
  have hsum : F.card + B.card + R₀.card = 12 := by
    rw [← Finset.card_union_of_disjoint hdisjFB,
        ← Finset.card_union_of_disjoint hdisjFBR, hcover, hR_card]
  omega

/-- **Exact rigidity for `κ = 6, m = 12` (Module #159):**
Forces `|F| = 1`, `|R₀| = 3`, `|B| = 8`, `∀ s ∈ R₀, |N_Y(s)| = 4`, and
`∀ b ∈ B, |N_X(b)| = 4 ∧ |N_Y(b)| = 3`. -/
theorem m2k_kappa6_exact_rigid {G : SimpleGraph V} [DecidableRel G.Adj]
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
    {r₀ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y) :
    let F  := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
    let B  := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
    let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
    F.card = 1 ∧ R₀.card = 3 ∧ B.card = 8 ∧
    (∀ s ∈ R₀, (Y.filter (fun y => G.Adj s y)).card = 4) ∧
    (∀ b ∈ B, (X.filter (fun x => G.Adj b x)).card = 4 ∧
              (Y.filter (fun y => G.Adj b y)).card = 3) := by
  intro F B R₀
  have hYR0_le : ∀ s ∈ R₀, (Y.filter (fun y => G.Adj s y)).card ≤ 4 := fun s hs =>
    m2k_kappa6_no_R0_deg5 hconn htree hpart hI_indep hR_card hX_card hY_card
      hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY hs
  have hYB_le : ∀ b ∈ B, (Y.filter (fun y => G.Adj b y)).card ≤ 3 := fun b hb =>
    degY_le_half_kappa_of_share_X htree hpart hI_indep hX_card hXI hYI hdisjXY
      hXY_union hr0R (Finset.mem_filter.mp hb).1 hX_adj hX_noY
      (Finset.mem_filter.mp hb).2.1
  have hYF_0 : ∑ r ∈ F, (Y.filter (fun y => G.Adj r y)).card = 0 :=
    Finset.sum_eq_zero (fun f hf => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact m2k_full_X_no_Y htree hpart hI_indep hX_card hXI hYI hdisjXY
        (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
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
  have hY_tot : ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card =
      ∑ b ∈ B, (Y.filter (fun y => G.Adj b y)).card +
      ∑ s ∈ R₀, (Y.filter (fun y => G.Adj s y)).card := by
    rw [← hcover, Finset.sum_union hdisjFBR, Finset.sum_union hdisjFB, hYF_0, zero_add]
  have hsumB_le : ∑ b ∈ B, (Y.filter (fun y => G.Adj b y)).card ≤ B.card * 3 := by
    calc ∑ b ∈ B, (Y.filter (fun y => G.Adj b y)).card
        ≤ ∑ _b ∈ B, 3 := Finset.sum_le_sum hYB_le
      _ = B.card * 3 := by simp
  have hsumR0_le : ∑ s ∈ R₀, (Y.filter (fun y => G.Adj s y)).card ≤ R₀.card * 4 := by
    calc ∑ s ∈ R₀, (Y.filter (fun y => G.Adj s y)).card
        ≤ ∑ _s ∈ R₀, 4 := Finset.sum_le_sum hYR0_le
      _ = R₀.card * 4 := by simp
  have hY_lo : 36 ≤ ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card := by
    rw [← sum_filter_adj_comm (G := G) Y R]
    calc 36 = ∑ _y ∈ Y, 6 := by simp [hY_card]
      _ ≤ ∑ y ∈ Y, (R.filter (fun r => G.Adj y r)).card :=
          Finset.sum_le_sum (fun y hy => hdegI y (hYI hy))
  have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨hr0R, hX_adj⟩⟩
  have hR0_le := m2k_R0_le_half_kappa (κ := 6) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change 2 * R₀.card ≤ 6 at hR0_le
  have hsum : F.card + B.card + R₀.card = 12 := by
    rw [← Finset.card_union_of_disjoint hdisjFB,
        ← Finset.card_union_of_disjoint hdisjFBR, hcover, hR_card]
  have hF1 : F.card = 1 := by omega
  have hR0_3 : R₀.card = 3 := by omega
  have hB8 : B.card = 8 := by omega
  have hsumB_eq : ∑ b ∈ B, (Y.filter (fun y => G.Adj b y)).card = ∑ _b ∈ B, 3 := by
    simp only [Finset.sum_const, smul_eq_mul, hB8]; omega
  have hsumR0_eq : ∑ s ∈ R₀, (Y.filter (fun y => G.Adj s y)).card = ∑ _s ∈ R₀, 4 := by
    simp only [Finset.sum_const, smul_eq_mul, hR0_3]; omega
  have hYB_eq : ∀ b ∈ B, (Y.filter (fun y => G.Adj b y)).card = 3 := fun b hb =>
    (Finset.sum_eq_sum_iff_of_le hYB_le).mp hsumB_eq b hb
  have hYR0_eq : ∀ s ∈ R₀, (Y.filter (fun y => G.Adj s y)).card = 4 := fun s hs =>
    (Finset.sum_eq_sum_iff_of_le hYR0_le).mp hsumR0_eq s hs
  have hXB_eq : ∀ b ∈ B, (X.filter (fun x => G.Adj b x)).card = 4 := by
    intro b hb
    have hgt := degX_gt_degY_of_share_X htree hpart hI_indep hX_card hXI hYI hdisjXY
      hXY_union hr0R (Finset.mem_filter.mp hb).1 hX_adj hX_noY
      (Finset.mem_filter.mp hb).2.1
    have hY3 := hYB_eq b hb
    let NX := X.filter (fun x => G.Adj b x)
    let NY := Y.filter (fun y => G.Adj b y)
    have hdisjN : Disjoint NX NY :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjXY
    have hsubI : NX ∪ NY ⊆ I :=
      Finset.union_subset ((Finset.filter_subset _ _).trans hXI)
        ((Finset.filter_subset _ _).trans hYI)
    have hle7 := card_indep_nbrs_le_of_tree_le htree
      (fun hm => (hpart b).mp (hsubI hm) (Finset.mem_filter.mp hb).1)
      (hI_indep.mono (fun _ hv => hsubI hv))
      (fun a ha => by
        rcases Finset.mem_union.mp ha with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · exact (Finset.mem_filter.mp h2).2)
    rw [Finset.card_union_of_disjoint hdisjN] at hle7
    change NX.card = 4
    change NY.card = 3 at hY3
    change NY.card + 1 ≤ NX.card at hgt
    omega
  exact ⟨hF1, hR0_3, hB8, hYR0_eq, fun b hb => ⟨hXB_eq b hb, hYB_eq b hb⟩⟩

end ProofGen.Conjecture199.GapEx1PrimeM2KK6Block
