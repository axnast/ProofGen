import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KR1GtK

/-!
# WOWII Conjecture 199 — Sharp `|R₀| ≤ κ / 2` & `|F| ≤ (κ - 2) / 2` (Module #145)

Cuts **both** `|R₀|` and `|F|` in HALF for **ALL `κ ≥ 2`** in the `m = 2κ` tight
case of corrected `(Gap-Ex1')`:

1. `κ(κ + 1) ≤ e(X, R) = |F|(κ + 1) + ∑_{b ∈ B} |N_X(b)|`.
2. For every `b ∈ B`, `|N_X(b)| + |N_Y(b)| ≤ κ + 1` (`card_indep_nbrs_le_of_tree_le`).
3. Combining (1)–(2) with `|F| + |B| + |R₀| = 2κ`:
   `∑_{b ∈ B} |N_Y(b)| ≤ (κ - |R₀|)(κ + 1)`.
4. Adding `∑_{r ∈ R₀} |N_Y(r)| ≤ |R₀|(κ - 1)` (#137):
   `κ² ≤ e(Y, R) ≤ (κ - |R₀|)(κ + 1) + |R₀|(κ - 1) = κ² + κ - 2|R₀|`
   `⇒ 2 * |R₀| ≤ κ`!

**Main theorems (zero `sorry`, zero custom axioms):**
1. **`m2k_R0_le_half_kappa`**: `2 * R₀.card ≤ κ` for ALL `κ ≥ 2`.
2. **`m2k_F_le_half_kappa_sub_2`**: `2 * F.card ≤ κ - 2` for ALL `κ ≥ 2`.
3. **`m2k_kappa4_exact_counts`**: for `κ = 4` (`m = 8`), **`|F| = 1 ∧ |R₀| = 2 ∧ |B| = 5`**!
4. **`m2k_kappa5_F_eq_1`**: for `κ = 5` (`m = 10`), **`|F| = 1`** (`r₀` unique!)!
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KHalfR0

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KBalance
open ProofGen.Conjecture199.GapEx1PrimeM2KFBR0
open ProofGen.Conjecture199.GapEx1PrimeM2KFltR0
open ProofGen.Conjecture199.GapEx1PrimeM2KR1GtK

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Sharp `2 * |R₀| ≤ κ` (`|R₀| ≤ κ / 2`) for ALL `κ ≥ 2` (Module #145).** -/
theorem m2k_R0_le_half_kappa {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    {r₀ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y) :
    2 * (R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)).card ≤ κ := by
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
  have hcard_sum : F.card + B.card + R₀.card = 2 * κ := by
    rw [← Finset.card_union_of_disjoint hdisjFB,
        ← Finset.card_union_of_disjoint hdisjFBR, hcover, hR_card]
  have hR0_lt : R₀.card < κ := m2k_R0_lt_kappa hκ2 hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  -- Lower bound on `∑_{r ∈ R} |N_X(r)|` and `∑_{r ∈ R} |N_Y(r)|`.
  have hX_lo : κ * (κ + 1) ≤ ∑ r ∈ R, (X.filter (fun x => G.Adj r x)).card := by
    rw [← sum_filter_adj_comm (G := G) X R]
    calc κ * (κ + 1) = ∑ _x ∈ X, κ := by simp [hX_card, Nat.mul_comm]
      _ ≤ ∑ x ∈ X, (R.filter (fun r => G.Adj x r)).card :=
          Finset.sum_le_sum (fun x hx => hdegI x (hXI hx))
  have hY_lo : κ * κ ≤ ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card := by
    rw [← sum_filter_adj_comm (G := G) Y R]
    calc κ * κ = ∑ _y ∈ Y, κ := by simp [hY_card]
      _ ≤ ∑ y ∈ Y, (R.filter (fun r => G.Adj y r)).card :=
          Finset.sum_le_sum (fun y hy => hdegI y (hYI hy))
  -- Split both sums over `F ⊔ B ⊔ R₀`.
  have hX_tot : ∑ r ∈ R, (X.filter (fun x => G.Adj r x)).card =
      ∑ r ∈ F, (X.filter (fun x => G.Adj r x)).card +
      ∑ r ∈ B, (X.filter (fun x => G.Adj r x)).card := by
    have h0 : ∑ r ∈ R₀, (X.filter (fun x => G.Adj r x)).card = 0 :=
      Finset.sum_eq_zero (fun r hr => by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact (Finset.mem_filter.mp hr).2)
    rw [← hcover, Finset.sum_union hdisjFBR, Finset.sum_union hdisjFB, h0, add_zero]
  have hY_tot : ∑ r ∈ R, (Y.filter (fun y => G.Adj r y)).card =
      ∑ r ∈ B, (Y.filter (fun y => G.Adj r y)).card +
      ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card := by
    have h0 : ∑ r ∈ F, (Y.filter (fun y => G.Adj r y)).card = 0 :=
      Finset.sum_eq_zero (fun f hf => by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact m2k_full_X_no_Y htree hpart hI_indep hX_card hXI hYI hdisjXY
          (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
    rw [← hcover, Finset.sum_union hdisjFBR, Finset.sum_union hdisjFB, h0, zero_add]
  have hX_F_le : ∑ r ∈ F, (X.filter (fun x => G.Adj r x)).card ≤ F.card * (κ + 1) := by
    calc ∑ r ∈ F, (X.filter (fun x => G.Adj r x)).card
        ≤ ∑ _r ∈ F, (κ + 1) := Finset.sum_le_sum (fun _ _ =>
            (Finset.card_filter_le X _).trans hX_card.le)
      _ = F.card * (κ + 1) := by simp
  have hB_sum_le : ∑ r ∈ B, (X.filter (fun x => G.Adj r x)).card +
      ∑ r ∈ B, (Y.filter (fun y => G.Adj r y)).card ≤ B.card * (κ + 1) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ b ∈ B, ((X.filter (fun x => G.Adj b x)).card + (Y.filter (fun y => G.Adj b y)).card)
        ≤ ∑ _b ∈ B, (κ + 1) := Finset.sum_le_sum (fun b hb => by
            let NX := X.filter (fun x => G.Adj b x)
            let NY := Y.filter (fun y => G.Adj b y)
            have hdisjN : Disjoint NX NY :=
              Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjXY
            have hsubI : NX ∪ NY ⊆ I :=
              Finset.union_subset ((Finset.filter_subset _ _).trans hXI)
                ((Finset.filter_subset _ _).trans hYI)
            have hle := card_indep_nbrs_le_of_tree_le htree
              (fun hm => (hpart b).mp (hsubI hm) (Finset.mem_filter.mp hb).1)
              (hI_indep.mono (fun _ hv => hsubI hv))
              (fun a ha => by
                rcases Finset.mem_union.mp ha with h1 | h2
                · exact (Finset.mem_filter.mp h1).2
                · exact (Finset.mem_filter.mp h2).2)
            rw [Finset.card_union_of_disjoint hdisjN] at hle
            change NX.card + NY.card ≤ κ + 1; omega)
      _ = B.card * (κ + 1) := by simp
  have hY_R0_le : ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card ≤ R₀.card * (κ - 1) := by
    calc ∑ r ∈ R₀, (Y.filter (fun y => G.Adj r y)).card
        ≤ ∑ _r ∈ R₀, (κ - 1) := Finset.sum_le_sum (fun r hr =>
            m2k_degY_le_kappa_sub_one_of_disj_X (by omega) hconn htree hpart hI_indep
              hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R
              (Finset.mem_filter.mp hr).1 hX_adj hX_noY (Finset.mem_filter.mp hr).2)
      _ = R₀.card * (κ - 1) := by simp
  -- Combine: `κ(κ+1) + κ² ≤ (F.card + B.card)(κ+1) + R₀.card(κ-1)`.
  have hcomb : κ * (κ + 1) + κ * κ ≤ (F.card + B.card) * (κ + 1) + R₀.card * (κ - 1) := by
    rw [Nat.add_mul]
    omega
  have hFB_eq : F.card + B.card = 2 * κ - R₀.card := by omega
  rw [hFB_eq] at hcomb
  have hLHS : κ * (κ + 1) + κ * κ = (2 * κ - R₀.card) * (κ + 1) + R₀.card * (κ + 1) - κ := by
    have hsplit : (2 * κ - R₀.card) * (κ + 1) + R₀.card * (κ + 1) = (2 * κ) * (κ + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : R₀.card ≤ 2 * κ)]
    rw [hsplit]
    have h1 : (2 * κ) * (κ + 1) = κ * (κ + 1) + κ * (κ + 1) := by
      rw [show 2 * κ = κ + κ by omega, Nat.add_mul]
    have h2 : κ * (κ + 1) = κ * κ + κ := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hdiff : R₀.card * (κ + 1) = R₀.card * (κ - 1) + 2 * R₀.card := by
    have : κ + 1 = (κ - 1) + 2 := by omega
    calc R₀.card * (κ + 1) = R₀.card * ((κ - 1) + 2) := by rw [this]
      _ = R₀.card * (κ - 1) + R₀.card * 2 := Nat.mul_add _ _ _
      _ = R₀.card * (κ - 1) + 2 * R₀.card := by rw [Nat.mul_comm R₀.card 2]
  change 2 * R₀.card ≤ κ
  omega

/-- **Sharp `2 * |F| ≤ κ - 2` for ALL `κ ≥ 2` (Module #145).** -/
theorem m2k_F_le_half_kappa_sub_2 {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    {r₀ : V} (hr0R : r₀ ∈ R)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_noY : ∀ y ∈ Y, ¬ G.Adj r₀ y) :
    2 * (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card ≤ κ - 2 := by
  let F := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  have h1 := m2k_F_mul_k_le_R0_mul_k_sub_2 hκ2 hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change F.card * κ ≤ R₀.card * (κ - 2) at h1
  have h2 := m2k_R0_le_half_kappa hκ2 hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change 2 * R₀.card ≤ κ at h2
  have hmul : (2 * F.card) * κ ≤ (κ - 2) * κ := by
    calc (2 * F.card) * κ = 2 * (F.card * κ) := Nat.mul_assoc 2 F.card κ
      _ ≤ 2 * (R₀.card * (κ - 2)) := Nat.mul_le_mul_left 2 h1
      _ = (2 * R₀.card) * (κ - 2) := (Nat.mul_assoc 2 R₀.card (κ - 2)).symm
      _ ≤ κ * (κ - 2) := Nat.mul_le_mul_right (κ - 2) h2
      _ = (κ - 2) * κ := Nat.mul_comm κ (κ - 2)
  exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < κ)

/-- **Exact counts for `κ = 4` (`m = 8`): `|F| = 1 ∧ |R₀| = 2 ∧ |B| = 5` (Module #145).** -/
theorem m2k_kappa4_exact_counts {G : SimpleGraph V} [DecidableRel G.Adj]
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
    (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card = 1 ∧
    (R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)).card = 2 ∧
    (R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))).card = 5 := by
  let F := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  let B := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  have hF1 : F.card = 1 := m2k_kappa4_F_eq_1 hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  have hR0_ge : 2 ≤ R₀.card := m2k_R0_ge_two_all_k (κ := 4) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  have hR0_le := m2k_R0_le_half_kappa (κ := 4) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change 2 * R₀.card ≤ 4 at hR0_le
  have hR0_2 : R₀.card = 2 := by omega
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
  have hsum : F.card + B.card + R₀.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisjFB,
        ← Finset.card_union_of_disjoint hdisjFBR, hcover, hR_card]
  have hB5 : B.card = 5 := by omega
  exact ⟨hF1, hR0_2, hB5⟩

/-- **For `κ = 5` (`m = 10`), `r₀` is the UNIQUE full-`X` vertex (`|F| = 1`) (Module #145).** -/
theorem m2k_kappa5_F_eq_1 {G : SimpleGraph V} [DecidableRel G.Adj]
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
    (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card = 1 := by
  have hpos : 1 ≤ (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card :=
    Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨hr0R, hX_adj⟩⟩
  have hle := m2k_F_le_half_kappa_sub_2 (κ := 5) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KHalfR0
