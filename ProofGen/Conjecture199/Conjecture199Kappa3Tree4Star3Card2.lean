import ProofGen.Conjecture199.Conjecture199Kappa3Tree4Star3

/-!
# WOWII Conjecture 199 — A.1: Complete `card = 2` & Singleton Exclusion in a `3`-Set Star (Module #389)

Completes the exact classification of **every** `r ∉ I` in a `TreeLe G 4` graph containing
a `3`-set star `{a, b, c}, {a, b, d}, {a, b, e}` (`a, b, c, d, e` distinct in `I`):

1. **`tree4_star3_forces_eq_pair_of_card2`**:
   For ANY `r ∉ I` with `(N_I(r)).card = 2` hitting `{a, b, c, d, e}`:
   **`N_I(r) = {a, b}`**!
2. **`tree4_star3_no_singleton_adj_triple`**:
   For ANY `rx, ry ∉ I` with `N_I(rx) = {x}` (`x ∉ {a, b, y}`) and `N_I(ry) = {a, b, y}`:
   **`¬ G.Adj rx ry`** (`|P1| + |P2| = 1 + 3 = 4 > 2`)!
3. **`tree4_star3_no_singleton_adj_pair`**:
   For ANY `rx, rp ∉ I` with `N_I(rx) = {x}` (`x ∉ {a, b}`) and `N_I(rp) = {a, b}`:
   **`¬ G.Adj rx rp`** (`|P1| + |P2| = 1 + 2 = 3 > 2`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4Star3Card2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa3Tree4SetFamily

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma no_hit_priv2_s {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r s : V} (hrI : r ∉ I) (hsI : s ∉ I)
    {p x y z : V} (hxy : x ≠ y)
    (hp : p ∈ I.filter (G.Adj r) ∧ p ∈ I.filter (G.Adj s))
    (hx : x ∈ I.filter (G.Adj r) ∧ x ∉ I.filter (G.Adj s))
    (hy : y ∈ I.filter (G.Adj r) ∧ y ∉ I.filter (G.Adj s))
    (hz : z ∈ I.filter (G.Adj s) ∧ z ∉ I.filter (G.Adj r)) : False := by
  have hhit : (I.filter (G.Adj r) ∩ I.filter (G.Adj s)).Nonempty :=
    ⟨p, Finset.mem_inter.mpr hp⟩
  rcases tree4_set_family_dichotomy htree hI hrI hsI hhit with hsub | hsub | ⟨_, hc1, _⟩
  · exact hx.2 (hsub hx.1)
  · exact hz.2 (hsub hz.1)
  · have hsub2 : ({x, y} : Finset V) ⊆ I.filter (G.Adj r) \ I.filter (G.Adj s) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_sdiff.mpr hx
      · exact Finset.mem_sdiff.mpr hy
    have hge := Finset.card_le_card hsub2
    rw [Finset.card_pair hxy] at hge
    omega

/-- **1. In a `3`-set star `{a,b,c}, {a,b,d}, {a,b,e}`, every `r ∉ I` with `|N_I(r)| = 2`
hitting `{a, b, c, d, e}` satisfies `N_I(r) = {a, b}` (Module #389).** -/
theorem tree4_star3_forces_eq_pair_of_card2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {a b c d e r1 r2 r3 r : V}
    (hnd : ([a, b, c, d, e] : List V).Nodup)
    (hr1I : r1 ∉ I) (hr2I : r2 ∉ I) (hr3I : r3 ∉ I) (hrI : r ∉ I)
    (hN1 : I.filter (G.Adj r1) = {a, b, c})
    (hN2 : I.filter (G.Adj r2) = {a, b, d})
    (hN3 : I.filter (G.Adj r3) = {a, b, e})
    (hr_card : (I.filter (G.Adj r)).card = 2)
    (hhit5 : (I.filter (G.Adj r) ∩ {a, b, c, d, e}).Nonempty) :
    I.filter (G.Adj r) = {a, b} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, ⟨hde, _⟩⟩ := hnd
  have ha_only : ∀ (ha : a ∈ I.filter (G.Adj r)) (hb : b ∉ I.filter (G.Adj r)), False := by
    intro har hbr
    have hex : (I.filter (G.Adj r) \ {a}).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (by simp [har])]; simp [hr_card])
    obtain ⟨w, hw⟩ := hex
    have hwr : w ∈ I.filter (G.Adj r) := (Finset.mem_sdiff.mp hw).1
    have hwa : w ≠ a := by simpa using (Finset.mem_sdiff.mp hw).2
    have hwb : w ≠ b := fun h => hbr (h ▸ hwr)
    by_cases hwc : w = c
    · exact no_hit_priv2_s htree hI hr2I hrI hbd
        ⟨by rw [hN2]; simp, har⟩
        ⟨by rw [hN2]; simp, hbr⟩
        ⟨by rw [hN2]; simp, fun hd => by
          have hEq : I.filter (G.Adj r) = {a, c} :=
            (Finset.eq_of_subset_of_card_le (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> [exact har; exact hwc ▸ hwr]) (by
              rw [Finset.card_pair hac, hr_card])).symm
          rw [hEq] at hd; simp [Ne.symm had, Ne.symm hcd] at hd⟩
        ⟨hwr, by rw [hN2]; simp [hwa, hwb, hwc.symm ▸ hcd]⟩
    · exact no_hit_priv2_s htree hI hr1I hrI hbc
        ⟨by rw [hN1]; simp, har⟩
        ⟨by rw [hN1]; simp, hbr⟩
        ⟨by rw [hN1]; simp, fun hc => by
          have hEq : I.filter (G.Adj r) = {a, w} :=
            (Finset.eq_of_subset_of_card_le (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption) (by
              rw [Finset.card_pair hwa.symm, hr_card])).symm
          rw [hEq] at hc; simp [Ne.symm hac, Ne.symm hwc] at hc⟩
        ⟨hwr, by rw [hN1]; simp [hwa, hwb, hwc]⟩
  have hb_only : ∀ (hb : b ∈ I.filter (G.Adj r)) (ha : a ∉ I.filter (G.Adj r)), False := by
    intro hbr har
    have hex : (I.filter (G.Adj r) \ {b}).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (by simp [hbr])]; simp [hr_card])
    obtain ⟨w, hw⟩ := hex
    have hwr : w ∈ I.filter (G.Adj r) := (Finset.mem_sdiff.mp hw).1
    have hwb : w ≠ b := by simpa using (Finset.mem_sdiff.mp hw).2
    have hwa : w ≠ a := fun h => har (h ▸ hwr)
    by_cases hwc : w = c
    · exact no_hit_priv2_s htree hI hr2I hrI had
        ⟨by rw [hN2]; simp, hbr⟩
        ⟨by rw [hN2]; simp, har⟩
        ⟨by rw [hN2]; simp, fun hd => by
          have hEq : I.filter (G.Adj r) = {b, c} :=
            (Finset.eq_of_subset_of_card_le (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> [exact hbr; exact hwc ▸ hwr]) (by
              rw [Finset.card_pair hbc, hr_card])).symm
          rw [hEq] at hd; simp [Ne.symm hbd, Ne.symm hcd] at hd⟩
        ⟨hwr, by rw [hN2]; simp [hwa, hwb, hwc.symm ▸ hcd]⟩
    · exact no_hit_priv2_s htree hI hr1I hrI hac
        ⟨by rw [hN1]; simp, hbr⟩
        ⟨by rw [hN1]; simp, har⟩
        ⟨by rw [hN1]; simp, fun hc => by
          have hEq : I.filter (G.Adj r) = {b, w} :=
            (Finset.eq_of_subset_of_card_le (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption) (by
              rw [Finset.card_pair hwb.symm, hr_card])).symm
          rw [hEq] at hc; simp [Ne.symm hbc, Ne.symm hwc] at hc⟩
        ⟨hwr, by rw [hN1]; simp [hwa, hwb, hwc]⟩
  by_cases ha : a ∈ I.filter (G.Adj r)
  · by_cases hb : b ∈ I.filter (G.Adj r)
    · exact (Finset.eq_of_subset_of_card_le (fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption) (by
        rw [Finset.card_pair hab, hr_card])).symm
    · exact (ha_only ha hb).elim
  · by_cases hb : b ∈ I.filter (G.Adj r)
    · exact (hb_only hb ha).elim
    · have hkill_x : ∀ {x rx : V}, rx ∉ I → I.filter (G.Adj rx) = {a, b, x} →
          x ∈ I.filter (G.Adj r) → False := by
        intro x rx hrxI hNx hxr
        have hex : (I.filter (G.Adj r) \ {x}).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (by simp [hxr])]; simp [hr_card])
        obtain ⟨w, hw⟩ := hex
        have hwr : w ∈ I.filter (G.Adj r) := (Finset.mem_sdiff.mp hw).1
        have hwx : w ≠ x := by simpa using (Finset.mem_sdiff.mp hw).2
        have hwa : w ≠ a := fun h => ha (h ▸ hwr)
        have hwb : w ≠ b := fun h => hb (h ▸ hwr)
        exact no_hit_priv2_s htree hI hrxI hrI hab
          ⟨by rw [hNx]; simp, hxr⟩
          ⟨by rw [hNx]; simp, ha⟩
          ⟨by rw [hNx]; simp, hb⟩
          ⟨hwr, by rw [hNx]; simp [hwa, hwb, hwx]⟩
      obtain ⟨u, hu⟩ := hhit5
      have hur := (Finset.mem_inter.mp hu).1
      have hu5 := (Finset.mem_inter.mp hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu5
      rcases hu5 with rfl | rfl | rfl | rfl | rfl
      · exact (ha hur).elim
      · exact (hb hur).elim
      · exact (hkill_x hr1I hN1 hur).elim
      · exact (hkill_x hr2I hN2 hur).elim
      · exact (hkill_x hr3I hN3 hur).elim

/-- **2. No singleton `{x}` (`x ∉ {a, b, y}`) can be adjacent to `{a, b, y}` (Module #389).** -/
theorem tree4_star3_no_singleton_adj_triple {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {a b x y rx ry : V}
    (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxy : x ≠ y)
    (hrxI : rx ∉ I) (hryI : ry ∉ I)
    (hNx : I.filter (G.Adj rx) = {x})
    (hNy : I.filter (G.Adj ry) = {a, b, y}) :
    ¬ G.Adj rx ry := by
  intro hadj
  have h12 : ¬ I.filter (G.Adj rx) ⊆ I.filter (G.Adj ry) := fun h => by
    have : x ∈ ({a, b, y} : Finset V) := by rw [← hNy]; exact h (by rw [hNx]; simp)
    simp [hxa, hxb, hxy] at this
  have h21 : ¬ I.filter (G.Adj ry) ⊆ I.filter (G.Adj rx) := fun h => by
    have : a ∈ ({x} : Finset V) := by rw [← hNx]; exact h (by rw [hNy]; simp)
    simp [hxa.symm] at this
  have ⟨_, hc2⟩ := tree4_adj_in_R_incomp_priv_one htree hI hrxI hryI hadj h12 h21
  have hsub : ({a, b} : Finset V) ⊆ I.filter (G.Adj ry) \ I.filter (G.Adj rx) := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;>
      exact Finset.mem_sdiff.mpr ⟨by rw [hNy]; simp, by rw [hNx]; simp [hxa.symm, hxb.symm]⟩
  have hge := Finset.card_le_card hsub
  rw [Finset.card_pair hab, hc2] at hge
  omega

/-- **3. No singleton `{x}` (`x ∉ {a, b}`) can be adjacent to `{a, b}` (Module #389).** -/
theorem tree4_star3_no_singleton_adj_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {a b x rx rp : V}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hrxI : rx ∉ I) (hrpI : rp ∉ I)
    (hNx : I.filter (G.Adj rx) = {x})
    (hNp : I.filter (G.Adj rp) = {a, b}) :
    ¬ G.Adj rx rp := by
  intro hadj
  have h12 : ¬ I.filter (G.Adj rx) ⊆ I.filter (G.Adj rp) := fun h => by
    have : x ∈ ({a, b} : Finset V) := by rw [← hNp]; exact h (by rw [hNx]; simp)
    simp [hxa, hxb] at this
  have h21 : ¬ I.filter (G.Adj rp) ⊆ I.filter (G.Adj rx) := fun h => by
    have : a ∈ ({x} : Finset V) := by rw [← hNx]; exact h (by rw [hNp]; simp)
    simp [hxa.symm] at this
  have ⟨_, hc2⟩ := tree4_adj_in_R_incomp_priv_one htree hI hrxI hrpI hadj h12 h21
  have hsub : ({a, b} : Finset V) ⊆ I.filter (G.Adj rp) \ I.filter (G.Adj rx) := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;>
      exact Finset.mem_sdiff.mpr ⟨by rw [hNp]; simp, by rw [hNx]; simp [hxa.symm, hxb.symm]⟩
  have hge := Finset.card_le_card hsub
  rw [Finset.card_pair hab, hc2] at hge
  omega

end ProofGen.Conjecture199.Kappa3Tree4Star3Card2
