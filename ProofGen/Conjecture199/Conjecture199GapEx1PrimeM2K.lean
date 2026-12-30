import ProofGen.Conjecture199.Conjecture199GapEx1PrimeTight

/-!
# WOWII Conjecture 199 — Tight-Case `(Gap-Ex1')` `m = 2κ` Cancellation & Partition Lemmas

Self-contained Lean 4 formalization of the exact unconditional theorems
controlling the residual `∃ r₁ ∈ R, ¬ G.Adj r₀ r₁ ∧ N_I(r₁) ∩ N_I(r₀) = ∅` case
of corrected **`(Gap-Ex1')`** (`connected, n > 1, excess ≤ 1, tree - 2 ≤ κ`):

1. **`symdiff_le_kappa_of_adj_or_share`**:
   Unified double-star / `P₃` double-star bound: under `TreeLe G (κ + 2)`, for ANY
   distinct `r₁, r₂ ∈ R` that are **either adjacent or share a neighbor in `I`**,
   `|A₁| + |A₂| ≤ κ` for any disjoint private neighbor sets `A₁, A₂ ⊆ I`.
2. **`dY_cancellation_lemma` (`|N_I(r₁)| ≤ κ - 1`):**
   If `X = N_I(r₀)` has `|X| = κ + 1`, `C = N_I(r₁)` is disjoint from `X`, and **some**
   bridge vertex `r ∉ I` (distinct from `r₀, r₁`) shares a neighbor in `X` with `r₀`
   **and** shares a neighbor in `C` with `r₁`, then **`C.card + 1 ≤ κ`**!
   (Works regardless of whether `r` is adjacent to `r₀` or `r₁`!)
3. **`no_adj_between_full_RX_RY`**:
   If `r₀` is complete to `X` (`|X| = κ + 1`), `r₁` is complete to `Y` (`|Y| = κ`,
   disjoint from `X`), and `TreeLe G (κ + 2)`, then **`¬ G.Adj r₀ r₁`**!
4. **`m2k_pure_partition_impossible`**:
   In any connected graph with `|R| = 2κ`, `|I| = 2κ + 1`, `δ_I ≥ κ`, `TreeLe G (κ + 2)`,
   and `X ⊆ I` of size `κ + 1` (`Y = I \ X` of size `κ`), if every `r ∈ R` has either
   `N_I(r) ⊆ X` or `N_I(r) ⊆ Y`, we get a contradiction via a double star of size `2κ + 3`!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.GapEx1PrimeM2K

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1PrimeTight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unified Symdiff Bound:** Under `TreeLe G (κ + 2)`, if `r₁ ≠ r₂` are either
adjacent or share a neighbor `x ∈ I`, then any disjoint private neighbor sets
`A₁, A₂ ⊆ I` satisfy `A₁.card + A₂.card ≤ κ`. -/
theorem symdiff_le_kappa_of_adj_or_share {G : SimpleGraph V} {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {r₁ r₂ : V} (hr12_ne : r₁ ≠ r₂)
    {A₁ A₂ : Finset V}
    (hlink : G.Adj r₁ r₂ ∨ ∃ x : V, x ∉ A₁ ∪ A₂ ∧ G.Adj r₁ x ∧ G.Adj r₂ x ∧
      G.IsIndepSet ((insert x (A₁ ∪ A₂) : Finset V) : Set V))
    (hdisjA : Disjoint A₁ A₂)
    (hr₁_not : r₁ ∉ A₁ ∪ A₂) (hr₂_not : r₂ ∉ A₁ ∪ A₂)
    (hI_indep : G.IsIndepSet ((A₁ ∪ A₂ : Finset V) : Set V))
    (hA₁_r₁ : ∀ a ∈ A₁, G.Adj r₁ a)
    (hA₁_no_r₂ : ∀ a ∈ A₁, ¬ G.Adj r₂ a)
    (hA₂_r₂ : ∀ a ∈ A₂, G.Adj r₂ a)
    (hA₂_no_r₁ : ∀ a ∈ A₂, ¬ G.Adj r₁ a) :
    A₁.card + A₂.card ≤ κ := by
  by_cases hadj : G.Adj r₁ r₂
  · by_contra hgt
    exact no_large_symdiff_edge_of_tree_le htree hr12_ne hdisjA hr₁_not hr₂_not
      hI_indep hA₁_r₁ hA₁_no_r₂ hA₂_r₂ hA₂_no_r₁ (by omega) hadj
  · rcases hlink with h | ⟨x, hx_not, hx1, hx2, hx_ind⟩
    · exact absurd h hadj
    · have := p3_symdiff_bound_of_tree_le htree hr12_ne hadj hx1 hx2
        hdisjA hx_not hr₁_not hr₂_not hx_ind hA₁_r₁ hA₁_no_r₂ hA₂_r₂ hA₂_no_r₁
      omega

/-- **`d_Y` Cancellation Lemma (`|N_I(r₁)| ≤ κ - 1`):**
Let `I` be an independent set in `G` with `TreeLe G (κ + 2)`, and let `r₀, r₁, r`
be vertices outside `I` with `r₀ ≠ r` and `r ≠ r₁`.
Let `X = N_I(r₀)` with `|X| = κ + 1`, and `C = N_I(r₁)` disjoint from `X`.
If `r` shares at least one neighbor in `X` with `r₀` **and** at least one neighbor
in `C` with `r₁`, then **`C.card + 1 ≤ κ`**! -/
theorem dY_cancellation_lemma {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {I : Finset V} (hI_indep : G.IsIndepSet (I : Set V))
    {r₀ r₁ r : V} (hr0_notI : r₀ ∉ I) (hr1_notI : r₁ ∉ I) (hr_notI : r ∉ I)
    (hr0r : r₀ ≠ r) (hrr1 : r ≠ r₁)
    {X C : Finset V} (hXI : X ⊆ I) (hCI : C ⊆ I) (hdisjXC : Disjoint X C)
    (hX_card : X.card = κ + 1)
    (hX_adj : ∀ x ∈ X, G.Adj r₀ x)
    (hX_all : ∀ i ∈ I, G.Adj r₀ i → i ∈ X)
    (hC_adj : ∀ c ∈ C, G.Adj r₁ c)
    (hC_all : ∀ i ∈ I, G.Adj r₁ i → i ∈ C)
    (hshare0 : ∃ x ∈ X, G.Adj r x)
    (hshare1 : ∃ c ∈ C, G.Adj r c) :
    C.card + 1 ≤ κ := by
  let Nr : Finset V := I.filter (fun i => G.Adj r i)
  -- Step 1: compare `r₀` and `r` on `X \ Nr` and `Nr \ X`.
  have h1 : (X \ Nr).card + (Nr \ X).card ≤ κ := by
    obtain ⟨x0, hx0X, hx0r⟩ := hshare0
    let A₁ := X \ Nr
    let B₁ := Nr \ X
    have hdisj1 : Disjoint A₁ B₁ := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_sdiff.mp hvA).1
    have hsub1 : A₁ ∪ B₁ ⊆ I := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact hXI (Finset.mem_sdiff.mp h).1
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
    have hno_x0 : x0 ∉ A₁ ∪ B₁ := by
      intro h
      rcases Finset.mem_union.mp h with hA | hB
      · exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_filter.mpr ⟨hXI hx0X, hx0r⟩)
      · exact (Finset.mem_sdiff.mp hB).2 hx0X
    have hsub1_x : insert x0 (A₁ ∪ B₁) ⊆ I := Finset.insert_subset (hXI hx0X) hsub1
    exact symdiff_le_kappa_of_adj_or_share htree hr0r
      (Or.inr ⟨x0, hno_x0, hX_adj x0 hx0X, hx0r, hI_indep.mono (by exact_mod_cast hsub1_x)⟩)
      hdisj1 (fun h => hr0_notI (hsub1 h)) (fun h => hr_notI (hsub1 h))
      (hI_indep.mono (by exact_mod_cast hsub1))
      (fun a ha => hX_adj a (Finset.mem_sdiff.mp ha).1)
      (fun a ha h => (Finset.mem_sdiff.mp ha).2
        (Finset.mem_filter.mpr ⟨hXI (Finset.mem_sdiff.mp ha).1, h⟩))
      (fun b hb => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2)
      (fun b hb h => (Finset.mem_sdiff.mp hb).2
        (hX_all b (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1 h))
  -- Step 2: compare `r` and `r₁` on `Nr \ C` and `C \ Nr`.
  have h2 : (Nr \ C).card + (C \ Nr).card ≤ κ := by
    obtain ⟨c0, hc0C, hc0r⟩ := hshare1
    let A₂ := Nr \ C
    let B₂ := C \ Nr
    have hdisj2 : Disjoint A₂ B₂ := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_sdiff.mp hvA).1
    have hsub2 : A₂ ∪ B₂ ⊆ I := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
      · exact hCI (Finset.mem_sdiff.mp h).1
    have hno_c0 : c0 ∉ A₂ ∪ B₂ := by
      intro h
      rcases Finset.mem_union.mp h with hA | hB
      · exact (Finset.mem_sdiff.mp hA).2 hc0C
      · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨hCI hc0C, hc0r⟩)
    have hsub2_c : insert c0 (A₂ ∪ B₂) ⊆ I := Finset.insert_subset (hCI hc0C) hsub2
    exact symdiff_le_kappa_of_adj_or_share htree hrr1
      (Or.inr ⟨c0, hno_c0, hc0r, hC_adj c0 hc0C, hI_indep.mono (by exact_mod_cast hsub2_c)⟩)
      hdisj2 (fun h => hr_notI (hsub2 h)) (fun h => hr1_notI (hsub2 h))
      (hI_indep.mono (by exact_mod_cast hsub2))
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2)
      (fun a ha h => (Finset.mem_sdiff.mp ha).2
        (hC_all a (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1 h))
      (fun b hb => hC_adj b (Finset.mem_sdiff.mp hb).1)
      (fun b hb h => (Finset.mem_sdiff.mp hb).2
        (Finset.mem_filter.mpr ⟨hCI (Finset.mem_sdiff.mp hb).1, h⟩))
  -- Step 3: pure set-cardinality cancellation!
  have hX_split : (X \ Nr).card + (Nr ∩ X).card = X.card := by
    have := Finset.card_sdiff_add_card_inter X Nr
    rwa [Finset.inter_comm X Nr] at this
  have hNr_sub : (Nr ∩ X).card ≤ (Nr \ C).card := by
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).1,
      Finset.disjoint_left.mp hdisjXC (Finset.mem_inter.mp hv).2⟩
  have hC_split : (C \ Nr).card + (Nr ∩ C).card = C.card := by
    have := Finset.card_sdiff_add_card_inter C Nr
    rwa [Finset.inter_comm C Nr] at this
  have hNC_sub : (Nr ∩ C).card ≤ (Nr \ X).card := by
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).1,
      Finset.disjoint_right.mp hdisjXC (Finset.mem_inter.mp hv).2⟩
  omega

/-- No edge between a vertex complete to `X` (`|X| = κ + 1`) and a vertex complete
to `Y` (`|Y| = κ`, disjoint from `X`) under `TreeLe G (κ + 2)`! -/
theorem no_adj_between_full_RX_RY {G : SimpleGraph V} {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {I X Y : Finset V} (hI_indep : G.IsIndepSet (I : Set V))
    (hXI : X ⊆ I) (hYI : Y ⊆ I) (hdisjXY : Disjoint X Y)
    (hX_card : X.card = κ + 1) (hY_card : Y.card = κ)
    {a b : V} (ha_notI : a ∉ I) (hb_notI : b ∉ I) (hab_ne : a ≠ b)
    (ha_X : ∀ x ∈ X, G.Adj a x) (ha_no_Y : ∀ y ∈ Y, ¬ G.Adj a y)
    (hb_Y : ∀ y ∈ Y, G.Adj b y) (hb_no_X : ∀ x ∈ X, ¬ G.Adj b x) :
    ¬ G.Adj a b := by
  have hsub : X ∪ Y ⊆ I := Finset.union_subset hXI hYI
  exact no_large_symdiff_edge_of_tree_le htree hab_ne hdisjXY
    (fun h => ha_notI (hsub h)) (fun h => hb_notI (hsub h))
    (hI_indep.mono (by exact_mod_cast hsub))
    ha_X hb_no_X hb_Y ha_no_Y (by omega)

/-- Double-counting swap lemma for bipartite adjacency. -/
lemma sum_filter_adj_comm {G : SimpleGraph V} [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (B.filter (fun b => G.Adj a b)).card =
    ∑ b ∈ B, (A.filter (fun a => G.Adj b a)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  by_cases h : G.Adj a b
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-- Helper: any walk starting inside `S` and ending outside `S` has a step leaving `S`. -/
lemma walk_leaves_set {G : SimpleGraph V} {S : Finset V} {u v : V}
    (w : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b : V, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
  induction w with
  | nil => exact absurd hu hv
  | @cons x y _ hxy _ ih =>
    by_cases hy : y ∈ S
    · exact ih hy hv
    · exact ⟨x, y, hu, hy, hxy⟩

/-- **`m = 2κ, R_M = ∅` Pure Partition Impossibility (for ALL `κ ≥ 1`):**
In a connected graph with `I` independent, `R = V \ I`, `|R| = 2κ`, `|I| = 2κ + 1`,
`δ_I ≥ κ`, and `TreeLe G (κ + 2)`, if `I = X ⊔ Y` with `|X| = κ + 1, |Y| = κ` and
every `r ∈ R` sends edges to *only* `X` or *only* `Y`, contradiction! -/
theorem m2k_pure_partition_impossible {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ}
    (hκ : 1 ≤ κ)
    (hconn : G.Connected)
    (htree : TreeLe G (κ + 2))
    {I R X Y : Finset V}
    (hpart : ∀ v : V, v ∈ I ↔ v ∉ R)
    (hI_indep : G.IsIndepSet (I : Set V))
    (hR_card : R.card = 2 * κ)
    (hX_card : X.card = κ + 1) (hY_card : Y.card = κ)
    (hXY_union : X ∪ Y = I) (hdisjXY : Disjoint X Y)
    (hdegI : ∀ i ∈ I, κ ≤ (R.filter (fun r => G.Adj i r)).card)
    (hpure : ∀ r ∈ R, (∀ y ∈ Y, ¬ G.Adj r y) ∨ (∀ x ∈ X, ¬ G.Adj r x)) :
    False := by
  let RX : Finset V := R.filter (fun r => ∀ y ∈ Y, ¬ G.Adj r y)
  let RY : Finset V := R.filter (fun r => ∀ x ∈ X, ¬ G.Adj r x)
  have hXI : X ⊆ I := hXY_union ▸ Finset.subset_union_left
  have hYI : Y ⊆ I := hXY_union ▸ Finset.subset_union_right
  -- Lower bound on `RX.card`: `κ * (κ + 1) ≤ e(X, RX) ≤ RX.card * (κ + 1)` ⇒ `κ ≤ RX.card`.
  have hRX_ge : κ ≤ RX.card := by
    have hlo : κ * (κ + 1) ≤ ∑ x ∈ X, (RX.filter (fun r => G.Adj x r)).card := by
      calc κ * (κ + 1) = ∑ _x ∈ X, κ := by simp [hX_card, Nat.mul_comm]
        _ ≤ ∑ x ∈ X, (RX.filter (fun r => G.Adj x r)).card := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            have heq : R.filter (fun r => G.Adj x r) = RX.filter (fun r => G.Adj x r) := by
              ext r
              simp only [Finset.mem_filter, RX]
              constructor
              · rintro ⟨hrR, hxr⟩
                refine ⟨⟨hrR, ?_⟩, hxr⟩
                rcases hpure r hrR with h | h
                · exact h
                · exact absurd hxr.symm (h x hx)
              · rintro ⟨⟨hrR, _⟩, hxr⟩; exact ⟨hrR, hxr⟩
            rw [← heq]; exact hdegI x (hXI hx)
    have hswap := sum_filter_adj_comm (G := G) X RX
    have hhi : ∑ r ∈ RX, (X.filter (fun x => G.Adj r x)).card ≤ RX.card * (κ + 1) := by
      calc ∑ r ∈ RX, (X.filter (fun x => G.Adj r x)).card
          ≤ ∑ _r ∈ RX, (κ + 1) := Finset.sum_le_sum (fun r _ =>
              (Finset.card_filter_le X _).trans hX_card.le)
        _ = RX.card * (κ + 1) := by simp
    have hmul : κ * (κ + 1) ≤ RX.card * (κ + 1) := by omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  -- Lower bound on `RY.card`: `κ * κ ≤ e(Y, RY) ≤ RY.card * κ` ⇒ `κ ≤ RY.card`.
  have hRY_ge : κ ≤ RY.card := by
    have hlo : κ * κ ≤ ∑ y ∈ Y, (RY.filter (fun r => G.Adj y r)).card := by
      calc κ * κ = ∑ _y ∈ Y, κ := by simp [hY_card]
        _ ≤ ∑ y ∈ Y, (RY.filter (fun r => G.Adj y r)).card := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            have heq : R.filter (fun r => G.Adj y r) = RY.filter (fun r => G.Adj y r) := by
              ext r
              simp only [Finset.mem_filter, RY]
              constructor
              · rintro ⟨hrR, hyr⟩
                refine ⟨⟨hrR, ?_⟩, hyr⟩
                rcases hpure r hrR with h | h
                · exact absurd hyr.symm (h y hy)
                · exact h
              · rintro ⟨⟨hrR, _⟩, hyr⟩; exact ⟨hrR, hyr⟩
            rw [← heq]; exact hdegI y (hYI hy)
    have hswap := sum_filter_adj_comm (G := G) Y RY
    have hhi : ∑ r ∈ RY, (Y.filter (fun y => G.Adj r y)).card ≤ RY.card * κ := by
      calc ∑ r ∈ RY, (Y.filter (fun y => G.Adj r y)).card
          ≤ ∑ _r ∈ RY, κ := Finset.sum_le_sum (fun r _ =>
              (Finset.card_filter_le Y _).trans hY_card.le)
        _ = RY.card * κ := by simp
    have hmul : κ * κ ≤ RY.card * κ := by omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  -- `RX ∩ RY = ∅` (any vertex in both would be isolated in `G`, no — wait, it could have `R`-edges;
  -- still `|RX ∪ RY| ≤ |R| = 2κ`, and `e(X, RX \ RY) = e(X, RX)`!).
  let RX' := RX \ RY
  let RY' := RY \ RX
  have hRX_eq : ∀ r ∈ RX, (X.filter (fun x => G.Adj r x)).card ≤ κ + 1 :=
    fun r _ => (Finset.card_filter_le X _).trans hX_card.le
  have hRY_eq : ∀ r ∈ RY, (Y.filter (fun y => G.Adj r y)).card ≤ κ :=
    fun r _ => (Finset.card_filter_le Y _).trans hY_card.le
  -- Actually, any `r ∈ RX ∩ RY` has zero neighbors in `I`! Replace `RX` by `RX'` and `RY` by `RY'`.
  have hRX'_ge : κ ≤ RX'.card := by
    have hlo : κ * (κ + 1) ≤ ∑ x ∈ X, (RX'.filter (fun r => G.Adj x r)).card := by
      calc κ * (κ + 1) = ∑ _x ∈ X, κ := by simp [hX_card, Nat.mul_comm]
        _ ≤ ∑ x ∈ X, (RX'.filter (fun r => G.Adj x r)).card := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            have heq : R.filter (fun r => G.Adj x r) = RX'.filter (fun r => G.Adj x r) := by
              ext r; simp only [Finset.mem_filter, RX', Finset.mem_sdiff, RX, RY]
              constructor
              · rintro ⟨hrR, hxr⟩
                refine ⟨⟨⟨hrR, ?_⟩, fun ⟨_, hno⟩ => hno x hx hxr.symm⟩, hxr⟩
                rcases hpure r hrR with h | h
                · exact h
                · exact absurd hxr.symm (h x hx)
              · rintro ⟨⟨⟨hrR, _⟩, _⟩, hxr⟩; exact ⟨hrR, hxr⟩
            rw [← heq]; exact hdegI x (hXI hx)
    have hswap := sum_filter_adj_comm (G := G) X RX'
    have hhi : ∑ r ∈ RX', (X.filter (fun x => G.Adj r x)).card ≤ RX'.card * (κ + 1) := by
      calc ∑ r ∈ RX', (X.filter (fun x => G.Adj r x)).card
          ≤ ∑ _r ∈ RX', (κ + 1) := Finset.sum_le_sum (fun r _ => (Finset.card_filter_le X _).trans hX_card.le)
        _ = RX'.card * (κ + 1) := by simp
    exact Nat.le_of_mul_le_mul_right (by omega : κ * (κ + 1) ≤ RX'.card * (κ + 1)) (by omega)
  have hRY'_ge : κ ≤ RY'.card := by
    have hlo : κ * κ ≤ ∑ y ∈ Y, (RY'.filter (fun r => G.Adj y r)).card := by
      calc κ * κ = ∑ _y ∈ Y, κ := by simp [hY_card]
        _ ≤ ∑ y ∈ Y, (RY'.filter (fun r => G.Adj y r)).card := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            have heq : R.filter (fun r => G.Adj y r) = RY'.filter (fun r => G.Adj y r) := by
              ext r; simp only [Finset.mem_filter, RY', Finset.mem_sdiff, RX, RY]
              constructor
              · rintro ⟨hrR, hyr⟩
                refine ⟨⟨⟨hrR, ?_⟩, fun ⟨_, hno⟩ => hno y hy hyr.symm⟩, hyr⟩
                rcases hpure r hrR with h | h
                · exact absurd hyr.symm (h y hy)
                · exact h
              · rintro ⟨⟨⟨hrR, _⟩, _⟩, hyr⟩; exact ⟨hrR, hyr⟩
            rw [← heq]; exact hdegI y (hYI hy)
    have hswap := sum_filter_adj_comm (G := G) Y RY'
    have hhi : ∑ r ∈ RY', (Y.filter (fun y => G.Adj r y)).card ≤ RY'.card * κ := by
      calc ∑ r ∈ RY', (Y.filter (fun y => G.Adj r y)).card
          ≤ ∑ _r ∈ RY', κ := Finset.sum_le_sum (fun r _ => (Finset.card_filter_le Y _).trans hY_card.le)
        _ = RY'.card * κ := by simp
    exact Nat.le_of_mul_le_mul_right (by omega : κ * κ ≤ RY'.card * κ) (by omega)
  have hdisj' : Disjoint RX' RY' := by
    rw [Finset.disjoint_left]
    intro r hrX hrY
    exact (Finset.mem_sdiff.mp hrY).2 (Finset.mem_sdiff.mp hrX).1
  have hsubR : RX' ∪ RY' ⊆ R := Finset.union_subset
    (fun r hr => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1)
    (fun r hr => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1)
  have hunion_card : (RX' ∪ RY').card = RX'.card + RY'.card := Finset.card_union_of_disjoint hdisj'
  have hunion_le : (RX' ∪ RY').card ≤ 2 * κ := (Finset.card_le_card hsubR).trans hR_card.le
  have hRX'_card : RX'.card = κ := by omega
  have hRY'_card : RY'.card = κ := by omega
  have hR_eq : R = RX' ∪ RY' := (Finset.eq_of_subset_of_card_le hsubR (by omega)).symm
  -- Every `r ∈ RX'` is complete to `X`, and every `r ∈ RY'` is complete to `Y`!
  have hall_X : ∀ r ∈ RX', ∀ x ∈ X, G.Adj r x := by
    have hsum_eq : ∑ r ∈ RX', (X.filter (fun x => G.Adj r x)).card = ∑ _r ∈ RX', (κ + 1) := by
      have hlo : κ * (κ + 1) ≤ ∑ x ∈ X, (RX'.filter (fun r => G.Adj x r)).card := by
        calc κ * (κ + 1) = ∑ _x ∈ X, κ := by simp [hX_card, Nat.mul_comm]
          _ ≤ ∑ x ∈ X, (RX'.filter (fun r => G.Adj x r)).card := Finset.sum_le_sum (fun x hx => by
              have heq : R.filter (fun r => G.Adj x r) = RX'.filter (fun r => G.Adj x r) := by
                ext r; simp only [Finset.mem_filter, RX', Finset.mem_sdiff, RX, RY]
                constructor
                · rintro ⟨hrR, hxr⟩
                  refine ⟨⟨⟨hrR, (hpure r hrR).resolve_right (fun h => h x hx hxr.symm)⟩,
                    fun ⟨_, hno⟩ => hno x hx hxr.symm⟩, hxr⟩
                · rintro ⟨⟨⟨hrR, _⟩, _⟩, hxr⟩; exact ⟨hrR, hxr⟩
              rw [← heq]; exact hdegI x (hXI hx))
      have hswap := sum_filter_adj_comm (G := G) X RX'
      have hle_each : ∀ r ∈ RX', (X.filter (fun x => G.Adj r x)).card ≤ κ + 1 :=
        fun r _ => (Finset.card_filter_le X _).trans hX_card.le
      have hhi : ∑ r ∈ RX', (X.filter (fun x => G.Adj r x)).card ≤ κ * (κ + 1) := by
        calc ∑ r ∈ RX', (X.filter (fun x => G.Adj r x)).card
            ≤ ∑ _r ∈ RX', (κ + 1) := Finset.sum_le_sum hle_each
          _ = κ * (κ + 1) := by simp [hRX'_card]
      simp only [Finset.sum_const, smul_eq_mul, hRX'_card]; omega
    intro r hr x hx
    have hle_each : ∀ r' ∈ RX', (X.filter (fun x' => G.Adj r' x')).card ≤ κ + 1 :=
      fun r' _ => (Finset.card_filter_le X _).trans hX_card.le
    have hcard_eq : (X.filter (fun x' => G.Adj r x')).card = X.card := by
      have := (Finset.sum_eq_sum_iff_of_le hle_each).mp hsum_eq r hr
      omega
    have hfeq : X.filter (fun x' => G.Adj r x') = X :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
    exact (Finset.mem_filter.mp (hfeq.symm ▸ hx)).2
  have hall_Y : ∀ r ∈ RY', ∀ y ∈ Y, G.Adj r y := by
    have hsum_eq : ∑ r ∈ RY', (Y.filter (fun y => G.Adj r y)).card = ∑ _r ∈ RY', κ := by
      have hlo : κ * κ ≤ ∑ y ∈ Y, (RY'.filter (fun r => G.Adj y r)).card := by
        calc κ * κ = ∑ _y ∈ Y, κ := by simp [hY_card]
          _ ≤ ∑ y ∈ Y, (RY'.filter (fun r => G.Adj y r)).card := Finset.sum_le_sum (fun y hy => by
              have heq : R.filter (fun r => G.Adj y r) = RY'.filter (fun r => G.Adj y r) := by
                ext r; simp only [Finset.mem_filter, RY', Finset.mem_sdiff, RX, RY]
                constructor
                · rintro ⟨hrR, hyr⟩
                  refine ⟨⟨⟨hrR, (hpure r hrR).resolve_left (fun h => h y hy hyr.symm)⟩,
                    fun ⟨_, hno⟩ => hno y hy hyr.symm⟩, hyr⟩
                · rintro ⟨⟨⟨hrR, _⟩, _⟩, hyr⟩; exact ⟨hrR, hyr⟩
              rw [← heq]; exact hdegI y (hYI hy))
      have hswap := sum_filter_adj_comm (G := G) Y RY'
      have hle_each : ∀ r ∈ RY', (Y.filter (fun y => G.Adj r y)).card ≤ κ :=
        fun r _ => (Finset.card_filter_le Y _).trans hY_card.le
      have hhi : ∑ r ∈ RY', (Y.filter (fun y => G.Adj r y)).card ≤ κ * κ := by
        calc ∑ r ∈ RY', (Y.filter (fun y => G.Adj r y)).card
            ≤ ∑ _r ∈ RY', κ := Finset.sum_le_sum hle_each
          _ = κ * κ := by simp [hRY'_card]
      simp only [Finset.sum_const, smul_eq_mul, hRY'_card]; omega
    intro r hr y hy
    have hle_each : ∀ r' ∈ RY', (Y.filter (fun y' => G.Adj r' y')).card ≤ κ :=
      fun r' _ => (Finset.card_filter_le Y _).trans hY_card.le
    have hcard_eq : (Y.filter (fun y' => G.Adj r y')).card = Y.card := by
      have := (Finset.sum_eq_sum_iff_of_le hle_each).mp hsum_eq r hr
      omega
    have hfeq : Y.filter (fun y' => G.Adj r y') = Y :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
    exact (Finset.mem_filter.mp (hfeq.symm ▸ hy)).2
  -- By connectivity, there must be an edge crossing from `X ∪ RX'` to `Y ∪ RY'`.
  let sideX := X ∪ RX'
  have hXne : RX'.Nonempty := Finset.card_pos.mp (by omega)
  have hYne : RY'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0⟩ := hXne
  obtain ⟨v0, hv0⟩ := hYne
  obtain ⟨w⟩ := hconn.preconnected u0 v0
  -- Find first step of `w` leaving `sideX`.
  have hcross : ∃ a b : V, a ∈ sideX ∧ b ∉ sideX ∧ G.Adj a b := by
    have hu_in : u0 ∈ sideX := Finset.mem_union_right _ hu0
    have hv_out : v0 ∉ sideX := by
      intro hv
      rcases Finset.mem_union.mp hv with hvX | hvRX'
      · have hvR : v0 ∈ R := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv0).1).1
        exact (hpart v0).mp (hXI hvX) hvR
      · exact Finset.disjoint_left.mp hdisj' hvRX' hv0
    exact walk_leaves_set w hu_in hv_out
  obtain ⟨a, b, ha_in, hb_out, hab⟩ := hcross
  have ha_RX' : a ∈ RX' := by
    rcases Finset.mem_union.mp ha_in with haX | haR
    · -- `a ∈ X` has neighbors only in `RX'` (since `I` is independent and `RY'` has no edges to `X`).
      exfalso
      have hbR : b ∈ R := by
        by_contra hnotR
        exact hI_indep (hXI haX) ((hpart b).mpr hnotR) (G.ne_of_adj hab) hab
      rw [hR_eq, Finset.mem_union] at hbR
      rcases hbR with hbRX | hbRY
      · exact hb_out (Finset.mem_union_right _ hbRX)
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hbRY).1).2 a haX hab.symm
    · exact haR
  have hb_RY' : b ∈ RY' := by
    have hbR : b ∈ R := by
      by_contra hnotR
      have hbI : b ∈ I := (hpart b).mpr hnotR
      rw [← hXY_union, Finset.mem_union] at hbI
      rcases hbI with hbX | hbY
      · exact hb_out (Finset.mem_union_left _ hbX)
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha_RX').1).2 b hbY hab
    rw [hR_eq, Finset.mem_union] at hbR
    exact hbR.resolve_left (fun h => hb_out (Finset.mem_union_right _ h))
  exact no_adj_between_full_RX_RY htree hI_indep hXI hYI hdisjXY hX_card hY_card
    (fun h => (hpart a).mp h (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha_RX').1).1)
    (fun h => (hpart b).mp h (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb_RY').1).1)
    (G.ne_of_adj hab)
    (hall_X a ha_RX')
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha_RX').1).2
    (hall_Y b hb_RY')
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb_RY').1).2
    hab

end ProofGen.Conjecture199.GapEx1PrimeM2K
