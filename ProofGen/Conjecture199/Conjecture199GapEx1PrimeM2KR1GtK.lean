import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KFltR0

/-!
# WOWII Conjecture 199 — Strict `|R₁| > κ`, `|R₀| < κ`, & `κ = 4 ⇒ |F| = 1` (Module #144)

Sharpens Module #137 (`|R₁| ≥ κ`) to **`|R₁| > κ`** (equivalently **`|R₀| < κ`**)
for **ALL `κ ≥ 2`** in the `m = 2κ` tight case of corrected `(Gap-Ex1')`!

Proof (4 lines):
- `κ(κ + 1) ≤ e(X, R) ≤ |F|(κ + 1) + |B|κ = |R₁|κ + |F|`,
- Module #143 gives **`|F| < κ`**, so `κ² + κ < |R₁|κ + κ`,
- Hence **`κ < |R₁|`** and **`|R₀| = 2κ - |R₁| < κ`**!

**Main theorems (zero `sorry`, zero custom axioms):**
1. **`m2k_R1_gt_kappa`**: `κ < R₁.card`.
2. **`m2k_R0_lt_kappa`**: `R₀.card < κ`.
3. **`m2k_F_mul_k_le_k1_k2`**: `F.card * κ ≤ (κ - 1) * (κ - 2)`.
4. **`m2k_kappa4_F_eq_1`**: for `κ = 4` (`m = 8`), **`F.card = 1`** (`r₀` is unique!).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KR1GtK

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2K
open ProofGen.Conjecture199.GapEx1PrimeM2KFltR0

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Strict `|R₁| > κ` for ALL `κ ≥ 2` (Module #144).** -/
theorem m2k_R1_gt_kappa {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    κ < (R.filter (fun r => ∃ x ∈ X, G.Adj r x)).card := by
  let F := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  let B := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
  let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
  have hF_lt : F.card < κ := m2k_F_lt_kappa hκ2 hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  have hdisjFB : Disjoint F B := by
    rw [Finset.disjoint_left]; intro r hf hb
    obtain ⟨x, hxX, hno⟩ := (Finset.mem_filter.mp hb).2.2
    exact hno ((Finset.mem_filter.mp hf).2 x hxX)
  have hFB_eq : F ∪ B = R₁ := by
    ext r; simp only [Finset.mem_union, F, B, R₁, Finset.mem_filter]
    constructor
    · rintro (⟨h, hall⟩ | ⟨h, hex, _⟩)
      · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
        exact ⟨h, x0, hx0, hall x0 hx0⟩
      · exact ⟨h, hex⟩
    · rintro ⟨h, hex⟩
      by_cases hno : ∃ x ∈ X, ¬ G.Adj r x
      · exact Or.inr ⟨h, hex, hno⟩
      · push Not at hno; exact Or.inl ⟨h, hno⟩
  have hR1_card : R₁.card = F.card + B.card := by
    rw [← hFB_eq, Finset.card_union_of_disjoint hdisjFB]
  have hlo : κ * (κ + 1) ≤ ∑ r ∈ R₁, (X.filter (fun x => G.Adj r x)).card := by
    have hswap := sum_filter_adj_comm (G := G) X R₁
    rw [← hswap]
    calc κ * (κ + 1) = ∑ _x ∈ X, κ := by simp [hX_card, Nat.mul_comm]
      _ ≤ ∑ x ∈ X, (R₁.filter (fun r => G.Adj x r)).card := Finset.sum_le_sum (fun x hx => by
          have heq : R.filter (fun r => G.Adj x r) = R₁.filter (fun r => G.Adj x r) := by
            ext r; simp only [Finset.mem_filter, R₁]
            constructor
            · rintro ⟨hrR, hxr⟩; exact ⟨⟨hrR, x, hx, hxr.symm⟩, hxr⟩
            · rintro ⟨⟨hrR, _⟩, hxr⟩; exact ⟨hrR, hxr⟩
          rw [← heq]; exact hdegI x (hXI hx))
  have hsum_F : ∑ r ∈ F, (X.filter (fun x => G.Adj r x)).card ≤ F.card * (κ + 1) := by
    calc ∑ r ∈ F, (X.filter (fun x => G.Adj r x)).card
        ≤ ∑ _r ∈ F, (κ + 1) := Finset.sum_le_sum (fun _ _ =>
            (Finset.card_filter_le X _).trans hX_card.le)
      _ = F.card * (κ + 1) := by simp
  have hsum_B : ∑ r ∈ B, (X.filter (fun x => G.Adj r x)).card ≤ B.card * κ := by
    calc ∑ r ∈ B, (X.filter (fun x => G.Adj r x)).card
        ≤ ∑ _r ∈ B, κ := Finset.sum_le_sum (fun b hb => by
            obtain ⟨x, hxX, hno⟩ := (Finset.mem_filter.mp hb).2.2
            have hlt : (X.filter (fun z => G.Adj b z)).card < X.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.filter_subset _ _, fun he =>
                  hno (Finset.mem_filter.mp (he.symm ▸ hxX)).2⟩)
            omega)
      _ = B.card * κ := by simp
  have htot : ∑ r ∈ R₁, (X.filter (fun x => G.Adj r x)).card ≤ R₁.card * κ + F.card := by
    rw [← hFB_eq, Finset.sum_union hdisjFB]
    have h1 : F.card * (κ + 1) + B.card * κ = (F.card + B.card) * κ + F.card := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega
    rw [Finset.card_union_of_disjoint hdisjFB]
    omega
  have hmul : κ * κ < R₁.card * κ := by
    have h1 : κ * κ + κ ≤ R₁.card * κ + F.card := by
      have : κ * (κ + 1) = κ * κ + κ := by rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Strict `|R₀| < κ` for ALL `κ ≥ 2` (Module #144).** -/
theorem m2k_R0_lt_kappa {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    (R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)).card < κ := by
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  let R₁ := R.filter (fun r => ∃ x ∈ X, G.Adj r x)
  have hgt : κ < R₁.card := m2k_R1_gt_kappa hκ2 hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  have hdisj : Disjoint R₀ R₁ := by
    rw [Finset.disjoint_left]; intro r h0 h1
    obtain ⟨x, hxX, hrx⟩ := (Finset.mem_filter.mp h1).2
    exact (Finset.mem_filter.mp h0).2 x hxX hrx
  have hcov : R₀ ∪ R₁ = R := by
    ext r; simp only [Finset.mem_union, R₀, R₁, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hrR
      by_cases hX : ∃ x ∈ X, G.Adj r x
      · exact Or.inr ⟨hrR, hX⟩
      · push Not at hX; exact Or.inl ⟨hrR, hX⟩
  have hsum : R₀.card + R₁.card = 2 * κ := by
    rw [← Finset.card_union_of_disjoint hdisj, hcov, hR_card]
  change R₀.card < κ
  omega

/-- **Upper bound `|F|·κ ≤ (κ - 1)(κ - 2)` for ALL `κ ≥ 2` (Module #144).** -/
theorem m2k_F_mul_k_le_k1_k2 {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card * κ ≤ (κ - 1) * (κ - 2) := by
  have h1 := m2k_F_mul_k_le_R0_mul_k_sub_2 hκ2 hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  have h2 := m2k_R0_lt_kappa hκ2 hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

/-- **For `κ = 4` (`m = 8`), `r₀` is the UNIQUE full-`X` vertex (`|F| = 1`) (Module #144).** -/
theorem m2k_kappa4_F_eq_1 {G : SimpleGraph V} [DecidableRel G.Adj]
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
    (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card = 1 := by
  have hpos : 1 ≤ (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card :=
    Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨hr0R, hX_adj⟩⟩
  have hle := m2k_F_mul_k_le_k1_k2 (κ := 4) (by omega) hconn htree hpart hI_indep
    hR_card hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KR1GtK
