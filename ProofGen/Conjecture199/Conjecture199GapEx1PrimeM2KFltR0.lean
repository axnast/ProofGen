import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2KFBR0

/-!
# WOWII Conjecture 199 — Exact `|F|·κ ≤ |R₀|·(κ - 2)` & `|F| < |R₀|` (Module #143)

Multiplies Module #142's `m2k_FBR0_Y_edge_upper`
(`κ² ≤ |B|·(κ / 2) + |R₀|·(κ - 1)`) by `2`, uses `2·(κ / 2) ≤ κ` and
`|F| + |B| + |R₀| = 2κ`, and cancels `|B|·κ` and `|R₀|·κ` to obtain:

1. **`m2k_F_mul_k_le_R0_mul_k_sub_2`**:
   **`F.card * κ ≤ R₀.card * (κ - 2)`** for ALL `κ ≥ 2`!
2. **`m2k_F_lt_R0`**:
   **`F.card < R₀.card`** for ALL `κ ≥ 2` (whenever `r₀ ∈ F`).
3. **`m2k_R0_ge_two_all_k`**:
   **`2 ≤ R₀.card`** for ALL `κ ≥ 2` (generalizing #140's `κ = 4` result!).
4. **`m2k_F_lt_kappa`**:
   **`F.card < κ`** for ALL `κ ≥ 2` (hence `κ + 1 ≤ B.card + R₀.card`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.GapEx1PrimeM2KFltR0

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeM2KFBR0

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

/-- **Exact `|F|·κ ≤ |R₀|·(κ - 2)` inequality for ALL `κ ≥ 2` (Module #143).** -/
theorem m2k_F_mul_k_le_R0_mul_k_sub_2 {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card * κ ≤
      (R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)).card * (κ - 2) := by
  let F := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  let B := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  have hsum : F.card + B.card + R₀.card = 2 * κ :=
    card_FBR0_eq (G := G) hR_card (Finset.card_pos.mp (by omega))
  have hineq := m2k_FBR0_Y_edge_upper (by omega) hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change κ * κ ≤ B.card * (κ / 2) + R₀.card * (κ - 1) at hineq
  have h2 : 2 * (κ * κ) ≤ B.card * κ + 2 * (R₀.card * (κ - 1)) := by
    calc 2 * (κ * κ)
        ≤ 2 * (B.card * (κ / 2) + R₀.card * (κ - 1)) := Nat.mul_le_mul_left 2 hineq
      _ = B.card * (2 * (κ / 2)) + 2 * (R₀.card * (κ - 1)) := by
          rw [Nat.mul_add, Nat.mul_left_comm 2 B.card (κ / 2)]
      _ ≤ B.card * κ + 2 * (R₀.card * (κ - 1)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left B.card (Nat.mul_div_le κ 2)) _
  have hLHS : 2 * (κ * κ) = F.card * κ + B.card * κ + R₀.card * κ := by
    have : 2 * (κ * κ) = (2 * κ) * κ := (Nat.mul_assoc 2 κ κ).symm
    rw [this, ← hsum, Nat.add_mul, Nat.add_mul]
  have hRHS : 2 * (R₀.card * (κ - 1)) = R₀.card * κ + R₀.card * (κ - 2) := by
    have : 2 * (κ - 1) = κ + (κ - 2) := by omega
    calc 2 * (R₀.card * (κ - 1)) = R₀.card * (2 * (κ - 1)) := Nat.mul_left_comm 2 R₀.card (κ - 1)
      _ = R₀.card * (κ + (κ - 2)) := by rw [this]
      _ = R₀.card * κ + R₀.card * (κ - 2) := Nat.mul_add _ _ _
  rw [hLHS, hRHS] at h2
  change F.card * κ ≤ R₀.card * (κ - 2)
  omega

/-- **Strict inequality `|F| < |R₀|` for ALL `κ ≥ 2` (Module #143).** -/
theorem m2k_F_lt_R0 {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card <
      (R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)).card := by
  let F := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  have hF_pos : 0 < F.card := Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨hr0R, hX_adj⟩⟩
  have hmul := m2k_F_mul_k_le_R0_mul_k_sub_2 hκ2 hconn htree hpart hI_indep hR_card
    hX_card hY_card hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change F.card * κ ≤ R₀.card * (κ - 2) at hmul
  have hR0_pos : 0 < R₀.card := by
    by_contra h0
    have : R₀.card = 0 := by omega
    rw [this, zero_mul] at hmul
    have : 0 < F.card * κ := Nat.mul_pos hF_pos (by omega)
    omega
  have hlt : F.card * κ < R₀.card * κ :=
    lt_of_le_of_lt hmul (Nat.mul_lt_mul_of_pos_left (by omega : κ - 2 < κ) hR0_pos)
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **For ALL `κ ≥ 2`, `2 ≤ |R₀|` (Module #143).** -/
theorem m2k_R0_ge_two_all_k {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    2 ≤ (R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)).card := by
  have hF_pos : 1 ≤ (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card :=
    Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨hr0R, hX_adj⟩⟩
  have hlt := m2k_F_lt_R0 hκ2 hconn htree hpart hI_indep hR_card hX_card hY_card
    hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  omega

/-- **For ALL `κ ≥ 2`, `|F| < κ` (Module #143).** -/
theorem m2k_F_lt_kappa {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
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
    (R.filter (fun r => ∀ x ∈ X, G.Adj r x)).card < κ := by
  let F := R.filter (fun r => ∀ x ∈ X, G.Adj r x)
  let B := R.filter (fun r => (∃ x ∈ X, G.Adj r x) ∧ (∃ x ∈ X, ¬ G.Adj r x))
  let R₀ := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  have hsum : F.card + B.card + R₀.card = 2 * κ :=
    card_FBR0_eq (G := G) hR_card (Finset.card_pos.mp (by omega))
  have hlt := m2k_F_lt_R0 hκ2 hconn htree hpart hI_indep hR_card hX_card hY_card
    hXI hYI hdisjXY hXY_union hdegI hr0R hX_adj hX_noY
  change F.card < R₀.card at hlt
  change F.card < κ
  omega

end ProofGen.Conjecture199.GapEx1PrimeM2KFltR0
