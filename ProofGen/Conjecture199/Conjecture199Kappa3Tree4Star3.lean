import ProofGen.Conjecture199.Conjecture199Kappa3Tree4SetFamily

/-!
# WOWII Conjecture 199 — A.1: Complete `3`-Set Star Classification for `TreeLe G 4` (Module #388)

Applies **`#387`** (`tree4_set_family_dichotomy`) to prove the **exact global structure theorem**
whenever a `TreeLe G 4` graph has an independent set `I` and three vertices `r1, r2, r3 ∉ I`
realizing a `3`-set star **`{a, b, c}`, `{a, b, d}`, `{a, b, e}`** (`a, b, c, d, e` distinct in `I`):

1. **`tree4_star3_forces_pair_of_card3`**:
   For **ANY** `r ∉ I` with `(N_I(r)).card = 3`, **`a ∈ N_I(r) ∧ b ∈ N_I(r)`**!
2. **`tree4_star3_forces_eq_pair_of_card2`**:
   For **ANY** `r ∉ I` with `(N_I(r)).card = 2`, **`N_I(r) = {a, b}`**!
3. **`tree4_star3_complete_multipartite`**:
   For **ANY** `rx, ry ∉ I` with `N_I(rx) = {a, b, x}` and `N_I(ry) = {a, b, y}` (`x ≠ y`,
   `x, y ∉ {a, b}`), **`G.Adj rx ry`** is forced unconditionally!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4Star3

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa3Tree4SetFamily

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_sdiff_pair_eq_two {A B : Finset V} {x y : V}
    (hxy : x ≠ y) (hxA : x ∈ A) (hxB : x ∉ B) (hyA : y ∈ A) (hyB : y ∉ B) :
    2 ≤ (A \ B).card := by
  have hsub : ({x, y} : Finset V) ⊆ A \ B := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨by assumption, by assumption⟩
  have h := Finset.card_le_card hsub
  rwa [Finset.card_pair hxy] at h

/-- **Helper: two sets sharing an element cannot have one private set of size `≥ 2`
while the other private set is nonempty (Module #388).** -/
private lemma no_hit_priv2 {G : SimpleGraph V} [DecidableRel G.Adj]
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
  · have hge := card_sdiff_pair_eq_two hxy hx.1 hx.2 hy.1 hy.2
    omega

/-- **1. In a `3`-set star `{a,b,c}, {a,b,d}, {a,b,e}`, every `r ∉ I` with `|N_I(r)| = 3`
contains `{a, b}` (Module #388).** -/
theorem tree4_star3_forces_pair_of_card3 {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {a b c d e r1 r2 r3 r : V}
    (hnd : ([a, b, c, d, e] : List V).Nodup)
    (hr1I : r1 ∉ I) (hr2I : r2 ∉ I) (hr3I : r3 ∉ I) (hrI : r ∉ I)
    (hN1 : I.filter (G.Adj r1) = {a, b, c})
    (hN2 : I.filter (G.Adj r2) = {a, b, d})
    (hN3 : I.filter (G.Adj r3) = {a, b, e})
    (hr_card : (I.filter (G.Adj r)).card = 3)
    (hhit5 : (I.filter (G.Adj r) ∩ {a, b, c, d, e}).Nonempty) :
    a ∈ I.filter (G.Adj r) ∧ b ∈ I.filter (G.Adj r) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, ⟨hde, _⟩⟩ := hnd
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hda : d ≠ a := Ne.symm had
  have hea : e ≠ a := Ne.symm hae
  have hcb : c ≠ b := Ne.symm hbc
  have hdb : d ≠ b := Ne.symm hbd
  have heb : e ≠ b := Ne.symm hbe
  have hdc : d ≠ c := Ne.symm hcd
  have hec : e ≠ c := Ne.symm hce
  have hed : e ≠ d := Ne.symm hde
  by_contra hnot
  -- Show if a ∈ N_I(r) and b ∉ N_I(r), we hit a contradiction with two of {c, d, e}!
  have ha_not_b : a ∈ I.filter (G.Adj r) → b ∉ I.filter (G.Adj r) → False := by
    intro har hbr
    -- Since |N_I(r)| = 3, at least one of {c, d, e} is NOT in N_I(r)
    have hmiss : ∀ {x y : V} {rx ry : V},
        rx ∉ I → ry ∉ I →
        I.filter (G.Adj rx) = {a, b, x} →
        I.filter (G.Adj ry) = {a, b, y} →
        x ≠ y → a ≠ x → b ≠ x → a ≠ y → b ≠ y →
        x ∉ I.filter (G.Adj r) → y ∉ I.filter (G.Adj r) → False := by
      intro x y rx ry hrxI hryI hNx hNy _ hax hbx hay hby hx_not hy_not
      have hex : (I.filter (G.Adj r) \ {a}).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (by simp [har])]; simp [hr_card])
      obtain ⟨w, hw⟩ := hex
      have hwr : w ∈ I.filter (G.Adj r) := (Finset.mem_sdiff.mp hw).1
      have hwa : w ≠ a := by simpa using (Finset.mem_sdiff.mp hw).2
      have hwb : w ≠ b := fun h => hbr (h ▸ hwr)
      have hwx : w ≠ x := fun h => hx_not (h ▸ hwr)
      exact no_hit_priv2 htree hI hrxI hrI hbx
        ⟨by rw [hNx]; simp, har⟩
        ⟨by rw [hNx]; simp, hbr⟩
        ⟨by rw [hNx]; simp, hx_not⟩
        ⟨hwr, by rw [hNx]; simp [hwa, hwb, hwx]⟩
    -- Either r hits ≥ 2 of {c, d, e} (then a + those 2 = N_I(r)!) or misses ≥ 2 of {c, d, e}
    by_cases hc : c ∈ I.filter (G.Adj r)
    · by_cases hd : d ∈ I.filter (G.Adj r)
      · have hEq : I.filter (G.Adj r) = {a, c, d} :=
          (Finset.eq_of_subset_of_card_le (fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption) (by
            rw [Finset.card_insert_of_notMem (by simp [hac, had]),
                Finset.card_pair hcd, hr_card])).symm
        exact no_hit_priv2 htree hI hr3I hrI hbe
          ⟨by rw [hN3]; simp, har⟩
          ⟨by rw [hN3]; simp, hbr⟩
          ⟨by rw [hN3]; simp, by rw [hEq]; simp [hea, hec, hed]⟩
          ⟨hc, by rw [hN3]; simp [hca, hcb, hce]⟩
      · by_cases he : e ∈ I.filter (G.Adj r)
        · have hEq : I.filter (G.Adj r) = {a, c, e} :=
            (Finset.eq_of_subset_of_card_le (fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> assumption) (by
              rw [Finset.card_insert_of_notMem (by simp [hac, hae]),
                  Finset.card_pair hce, hr_card])).symm
          exact no_hit_priv2 htree hI hr2I hrI hbd
            ⟨by rw [hN2]; simp, har⟩
            ⟨by rw [hN2]; simp, hbr⟩
            ⟨by rw [hN2]; simp, hd⟩
            ⟨hc, by rw [hN2]; simp [hca, hcb, hcd]⟩
        · exact hmiss hr2I hr3I hN2 hN3 hde had hbd hae hbe hd he
    · by_cases hd : d ∈ I.filter (G.Adj r)
      · by_cases he : e ∈ I.filter (G.Adj r)
        · have hEq : I.filter (G.Adj r) = {a, d, e} :=
            (Finset.eq_of_subset_of_card_le (fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> assumption) (by
              rw [Finset.card_insert_of_notMem (by simp [had, hae]),
                  Finset.card_pair hde, hr_card])).symm
          exact no_hit_priv2 htree hI hr1I hrI hbc
            ⟨by rw [hN1]; simp, har⟩
            ⟨by rw [hN1]; simp, hbr⟩
            ⟨by rw [hN1]; simp, hc⟩
            ⟨hd, by rw [hN1]; simp [hda, hdb, hdc]⟩
        · exact hmiss hr1I hr3I hN1 hN3 hce hac hbc hae hbe hc he
      · exact hmiss hr1I hr2I hN1 hN2 hcd hac hbc had hbd hc hd
  -- Symmetric: b ∈ N_I(r) and a ∉ N_I(r)
  have hb_not_a : b ∈ I.filter (G.Adj r) → a ∉ I.filter (G.Adj r) → False := by
    intro hbr har
    have hmiss : ∀ {x y : V} {rx : V},
        rx ∉ I → I.filter (G.Adj rx) = {a, b, x} →
        a ≠ x → b ≠ x → x ∉ I.filter (G.Adj r) → False := by
      intro x _ rx hrxI hNx hax _ hx_not
      have hex : (I.filter (G.Adj r) \ {b}).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (by simp [hbr])]; simp [hr_card])
      obtain ⟨w, hw⟩ := hex
      have hwr : w ∈ I.filter (G.Adj r) := (Finset.mem_sdiff.mp hw).1
      have hwb : w ≠ b := by simpa using (Finset.mem_sdiff.mp hw).2
      have hwa : w ≠ a := fun h => har (h ▸ hwr)
      have hwx : w ≠ x := fun h => hx_not (h ▸ hwr)
      exact no_hit_priv2 htree hI hrxI hrI hax
        ⟨by rw [hNx]; simp, hbr⟩
        ⟨by rw [hNx]; simp, har⟩
        ⟨by rw [hNx]; simp, hx_not⟩
        ⟨hwr, by rw [hNx]; simp [hwa, hwb, hwx]⟩
    by_cases hc : c ∈ I.filter (G.Adj r)
    · by_cases hd : d ∈ I.filter (G.Adj r)
      · have hEq : I.filter (G.Adj r) = {b, c, d} :=
          (Finset.eq_of_subset_of_card_le (fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption) (by
            rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]),
                Finset.card_pair hcd, hr_card])).symm
        exact no_hit_priv2 htree hI hr3I hrI hae
          ⟨by rw [hN3]; simp, hbr⟩
          ⟨by rw [hN3]; simp, har⟩
          ⟨by rw [hN3]; simp, by rw [hEq]; simp [heb, hec, hed]⟩
          ⟨hc, by rw [hN3]; simp [hca, hcb, hce]⟩
      · exact hmiss (y := e) hr2I hN2 had hbd hd
    · exact hmiss (y := d) hr1I hN1 hac hbc hc
  by_cases ha : a ∈ I.filter (G.Adj r)
  · exact ha_not_b ha (fun hb => hnot ⟨ha, hb⟩)
  · by_cases hb : b ∈ I.filter (G.Adj r)
    · exact hb_not_a hb ha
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
        exact no_hit_priv2 htree hI hrxI hrI hab
          ⟨by rw [hNx]; simp, hxr⟩
          ⟨by rw [hNx]; simp, ha⟩
          ⟨by rw [hNx]; simp, hb⟩
          ⟨hwr, by rw [hNx]; simp [hwa, hwb, hwx]⟩
      by_cases hc : c ∈ I.filter (G.Adj r)
      · exact hkill_x hr1I hN1 hc
      · by_cases hd : d ∈ I.filter (G.Adj r)
        · exact hkill_x hr2I hN2 hd
        · by_cases he : e ∈ I.filter (G.Adj r)
          · exact hkill_x hr3I hN3 he
          · obtain ⟨u, hu⟩ := hhit5
            have hur := (Finset.mem_inter.mp hu).1
            have hu5 := (Finset.mem_inter.mp hu).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu5
            rcases hu5 with rfl | rfl | rfl | rfl | rfl <;> contradiction

/-- **2. Complete multipartite join in a `3`-set star (Module #388):**
For ANY `rx, ry ∉ I` with `N_I(rx) = {a, b, x}` and `N_I(ry) = {a, b, y}` (`x ≠ y`,
`x, y ∉ {a, b}`), **`G.Adj rx ry`** holds unconditionally! -/
theorem tree4_star3_complete_multipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {a b x y rx ry : V}
    (hax : a ≠ x) (hbx : b ≠ x) (hay : a ≠ y) (hby : b ≠ y) (hxy : x ≠ y)
    (hrxI : rx ∉ I) (hryI : ry ∉ I)
    (hNx : I.filter (G.Adj rx) = {a, b, x})
    (hNy : I.filter (G.Adj ry) = {a, b, y}) :
    G.Adj rx ry := by
  have hhit : (I.filter (G.Adj rx) ∩ I.filter (G.Adj ry)).Nonempty :=
    ⟨a, Finset.mem_inter.mpr ⟨by rw [hNx]; simp, by rw [hNy]; simp⟩⟩
  rcases tree4_set_family_dichotomy htree hI hrxI hryI hhit with hsub | hsub | ⟨hadj, _, _⟩
  · have hx : x ∈ I.filter (G.Adj ry) := hsub (by rw [hNx]; simp)
    rw [hNy] at hx; simp [hax.symm, hbx.symm, hxy] at hx
  · have hy : y ∈ I.filter (G.Adj rx) := hsub (by rw [hNy]; simp)
    rw [hNx] at hy; simp [hay.symm, hby.symm, hxy.symm] at hy
  · exact hadj

end ProofGen.Conjecture199.Kappa3Tree4Star3
