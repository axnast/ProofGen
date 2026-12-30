import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg3Dom

/-!
# WOWII Conjecture 199 — A.1: Closing `|I| = 4, |R| = 4, ∀ r ∈ R, |N_I(r)| ≤ 2` (Module #262)

In ANY `2`-connected graph `G` with an independent set `I` of size `4`,
`R = Finset.univ \ I` of size `4` (`|V| = 8`), and `∀ r ∈ R, |N_I(r)| ≤ 2`:

1. **`biregular_two_of_indep4_compl4_deg_le_two`**:
   Double counting forces **`∀ r ∈ R, |N_I(r)| = 2`** and **`∀ x ∈ I, |N_R(x)| = 2`**!
2. **`hamPath_of_indep4_compl4_deg_le_two`**:
   **Unconditional Hamiltonian path of length 7 on ALL 8 vertices**
   (works for **ALL** `2`-connected graphs, doesn't even need `TreeLe G 4`!):
   - The `2`-regular bipartite graph `G[I, R]` on `4 + 4` vertices is either
     - a single `C₈` (`i0 - r0 - i1 - r1 - i2 - r2 - i3 - r3 - i0`, dropping 1 edge), or
     - `C₄ ⊔ C₄`, which connectedness joins by an `R`-edge `r0 - r2`, giving
       the explicit Hamiltonian path `i0 — r1 — i1 — r0 — r2 — i2 — r3 — i3`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4R4Deg2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemmaVConeKappa2

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_eq_two_pair {S : Finset V} (h : S.card = 2) {x : V} (hx : x ∈ S) :
    ∃ y ∈ S, y ≠ x ∧ S = {x, y} := by
  have h1 : (S.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, h]
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h1
  have hy_mem : y ∈ S.erase x := by rw [hy_eq]; exact Finset.mem_singleton_self y
  refine ⟨y, Finset.mem_of_mem_erase hy_mem, Finset.ne_of_mem_erase hy_mem, ?_⟩
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz; by_cases hzx : z = x
    · exact Or.inl hzx
    · have : z ∈ S.erase x := Finset.mem_erase.mpr ⟨hzx, hz⟩
      rw [hy_eq, Finset.mem_singleton] at this; exact Or.inr this
  · rintro (rfl | rfl) <;> [exact hx; exact Finset.mem_of_mem_erase hy_mem]

/-- When `|I| = 4`, `|V \ I| = 4`, `G` is `2`-connected, and every `r ∉ I` has
at most `2` neighbors in `I`, the bipartite graph `G[I, R]` is `2`-regular. -/
theorem biregular_two_of_indep4_compl4_deg_le_two {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI4 : I.card = 4) (hR4 : (Finset.univ \ I).card = 4)
    (hRle2 : open Classical in ∀ r ∈ Finset.univ \ I, (I.filter (G.Adj r)).card ≤ 2) :
    open Classical in
    (∀ r ∈ Finset.univ \ I, (I.filter (G.Adj r)).card = 2) ∧
    (∀ x ∈ I, ((Finset.univ \ I).filter (G.Adj x)).card = 2) := by
  classical
  let R : Finset V := Finset.univ \ I
  have hcardV : Fintype.card V = 8 := by
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ I)
    rw [Finset.card_univ, hI4] at h
    have hRc : R.card = 4 := hR4
    omega
  have hdegI_ge : ∀ x ∈ I, 2 ≤ (R.filter (G.Adj x)).card := fun x hx => by
    obtain ⟨S, hScard, hS⟩ := deg_ge_two_of_kappa_ge_two hG hκ2 (by omega) x
    have hsub : S ⊆ R.filter (G.Adj x) := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyI =>
        hI hx hyI (G.ne_of_adj (hS y hy)) (hS y hy)⟩, hS y hy⟩
    exact hScard.trans (Finset.card_le_card hsub)
  have hswap : ∑ x ∈ I, (R.filter (G.Adj x)).card = ∑ r ∈ R, (I.filter (G.Adj r)).card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro x _
    by_cases h : G.Adj x r
    · simp [h, h.symm]
    · simp [h, show ¬ G.Adj r x from fun hr => h hr.symm]
  have hsumI_ge : 8 ≤ ∑ x ∈ I, (R.filter (G.Adj x)).card :=
    calc 8 = ∑ _ ∈ I, 2 := by simp [hI4]
      _ ≤ _ := Finset.sum_le_sum hdegI_ge
  have hsumR_le : ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ 8 :=
    calc _ ≤ ∑ _ ∈ R, 2 := Finset.sum_le_sum hRle2
      _ = 8 := by simp [show R.card = 4 from hR4]
  have hsumI_eq : ∑ x ∈ I, (R.filter (G.Adj x)).card = 8 := by omega
  have hsumR_eq : ∑ r ∈ R, (I.filter (G.Adj r)).card = 8 := by omega
  refine ⟨fun r hr => ?_, fun x hx => ?_⟩
  · have hle := hRle2 r hr
    by_contra hne
    have hlt : (I.filter (G.Adj r)).card ≤ 1 := by omega
    have hrest : ∑ t ∈ R.erase r, (I.filter (G.Adj t)).card ≤ ∑ _ ∈ R.erase r, 2 :=
      Finset.sum_le_sum fun t ht => hRle2 t (Finset.mem_of_mem_erase ht)
    have hsplit := (Finset.add_sum_erase R (fun t => (I.filter (G.Adj t)).card) hr).symm
    have hcer : (R.erase r).card = 3 := by rw [Finset.card_erase_of_mem hr, show R.card = 4 from hR4]
    have hs : ∑ _ ∈ R.erase r, (2 : ℕ) = 6 := by simp [hcer]
    have hle_s : ∑ t ∈ R.erase r, (I.filter (G.Adj t)).card ≤ 6 := hs ▸ hrest
    omega
  · have hge := hdegI_ge x hx
    by_contra hne
    change (R.filter (G.Adj x)).card ≠ 2 at hne
    have hgt : 3 ≤ (R.filter (G.Adj x)).card := by omega
    have hrest : ∑ t ∈ I.erase x, (R.filter (G.Adj t)).card ≥ ∑ _ ∈ I.erase x, 2 :=
      Finset.sum_le_sum fun t ht => hdegI_ge t (Finset.mem_of_mem_erase ht)
    have hsplit := (Finset.add_sum_erase I (fun t => (R.filter (G.Adj t)).card) hx).symm
    have hcer : (I.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hI4]
    have hs : ∑ _ ∈ I.erase x, (2 : ℕ) = 6 := by simp [hcer]
    have hge_s : 6 ≤ ∑ t ∈ I.erase x, (R.filter (G.Adj t)).card := hs ▸ hrest
    omega

/-- **Unconditional closure of `|I| = 4, |V \ I| = 4, ∀ r ∈ R, |N_I(r)| ≤ 2` (Module #262):**
Every `2`-connected graph with this bipartition has an explicit Hamiltonian path
of length `7` on all `8` vertices (no `TreeLe G 4` needed!). -/
theorem hamPath_of_indep4_compl4_deg_le_two {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI4 : I.card = 4) (hR4 : (Finset.univ \ I).card = 4)
    (hRle2 : open Classical in ∀ r ∈ Finset.univ \ I, (I.filter (G.Adj r)).card ≤ 2) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let R : Finset V := Finset.univ \ I
  have hcardV : Fintype.card V = 8 := by
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ I)
    rw [Finset.card_univ, hI4] at h
    have hRc : R.card = 4 := hR4
    omega
  have hIR : ∀ x ∈ I, ∀ r ∈ R, x ≠ r := fun x hx r hr h =>
    (Finset.mem_sdiff.mp hr).2 (h ▸ hx)
  obtain ⟨hdegR, hdegI⟩ := biregular_two_of_indep4_compl4_deg_le_two hG hκ2 hI hI4 hR4 hRle2
  -- Start walking in the `2`-regular bipartite graph `G[I, R]`:
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  obtain ⟨r0, hr0_m⟩ := Finset.card_pos.mp (by rw [hdegI i0 hi0]; omega : 0 < (R.filter (G.Adj i0)).card)
  have hr0 : r0 ∈ R := (Finset.mem_filter.mp hr0_m).1
  have hi0r0 : G.Adj i0 r0 := (Finset.mem_filter.mp hr0_m).2
  -- Second neighbor `r3 ≠ r0` of `i0`
  obtain ⟨r3, hr3_m, hr3_ne0, hN_i0⟩ := card_eq_two_pair (hdegI i0 hi0) hr0_m
  have hr3 : r3 ∈ R := (Finset.mem_filter.mp hr3_m).1
  have hi0r3 : G.Adj i0 r3 := (Finset.mem_filter.mp hr3_m).2
  -- Second neighbor `i1 ≠ i0` of `r0`
  have hi0_in_r0 : i0 ∈ I.filter (G.Adj r0) := Finset.mem_filter.mpr ⟨hi0, hi0r0.symm⟩
  obtain ⟨i1, hi1_m, hi1_ne0, hN_r0⟩ := card_eq_two_pair (hdegR r0 hr0) hi0_in_r0
  have hi1 : i1 ∈ I := (Finset.mem_filter.mp hi1_m).1
  have hr0i1 : G.Adj r0 i1 := (Finset.mem_filter.mp hi1_m).2
  -- Second neighbor `r1 ≠ r0` of `i1`
  have hr0_in_i1 : r0 ∈ R.filter (G.Adj i1) := Finset.mem_filter.mpr ⟨hr0, hr0i1.symm⟩
  obtain ⟨r1, hr1_m, hr1_ne0, hN_i1⟩ := card_eq_two_pair (hdegI i1 hi1) hr0_in_i1
  have hr1 : r1 ∈ R := (Finset.mem_filter.mp hr1_m).1
  have hi1r1 : G.Adj i1 r1 := (Finset.mem_filter.mp hr1_m).2
  -- Split on whether `r1 = r3` (a `C₄` component!) or `r1 ≠ r3` (continues to an `8`-cycle!).
  by_cases hr13 : r1 = r3
  · -- **`C₄` component `{i0, r0, i1, r3}`!**
    subst r1
    have hremI_c : ((I.erase i0).erase i1).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi1_ne0, hi1⟩),
          Finset.card_erase_of_mem hi0, hI4]
    have hremR_c : ((R.erase r0).erase r3).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr3_ne0, hr3⟩),
          Finset.card_erase_of_mem hr0, show R.card = 4 from hR4]
    obtain ⟨i2, i3, hi23, hremI_eq⟩ := Finset.card_eq_two.mp hremI_c
    obtain ⟨r2, r4, hr24, hremR_eq⟩ := Finset.card_eq_two.mp hremR_c
    have hi2_m : i2 ∈ (I.erase i0).erase i1 := by rw [hremI_eq]; simp
    have hi3_m : i3 ∈ (I.erase i0).erase i1 := by rw [hremI_eq]; simp
    have hr2_m : r2 ∈ (R.erase r0).erase r3 := by rw [hremR_eq]; simp
    have hr4_m : r4 ∈ (R.erase r0).erase r3 := by rw [hremR_eq]; simp
    have hi2 : i2 ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi2_m)
    have hi3 : i3 ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi3_m)
    have hr2 : r2 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr2_m)
    have hr4 : r4 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr4_m)
    have hi2_0 : i2 ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi2_m)
    have hi2_1 : i2 ≠ i1 := Finset.ne_of_mem_erase hi2_m
    have hi3_0 : i3 ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi3_m)
    have hi3_1 : i3 ≠ i1 := Finset.ne_of_mem_erase hi3_m
    have hr2_0 : r2 ≠ r0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr2_m)
    have hr2_3 : r2 ≠ r3 := Finset.ne_of_mem_erase hr2_m
    have hr4_0 : r4 ≠ r0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr4_m)
    have hr4_3 : r4 ≠ r3 := Finset.ne_of_mem_erase hr4_m
    -- `{i2, i3}` have all their `R`-neighbors in `{r2, r4}` (since `r0, r3` are saturated by `{i0, i1}`).
    have hsat_r0 : ∀ x ∈ I, G.Adj r0 x → x = i0 ∨ x = i1 := fun x hx ha => by
      have hm : x ∈ I.filter (G.Adj r0) := Finset.mem_filter.mpr ⟨hx, ha⟩
      rw [hN_r0] at hm; simpa using hm
    have hsat_r3 : ∀ x ∈ I, G.Adj r3 x → x = i0 ∨ x = i1 := fun x hx ha => by
      have hN_r3 : I.filter (G.Adj r3) = {i0, i1} := by
        have hsub : ({i0, i1} : Finset V) ⊆ I.filter (G.Adj r3) := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hi0, hi0r3.symm⟩
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hi1, hi1r1.symm⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hi1_ne0.symm, hdegR r3 hr3])).symm
      have hm : x ∈ I.filter (G.Adj r3) := Finset.mem_filter.mpr ⟨hx, ha⟩
      rw [hN_r3] at hm; simpa using hm
    have hsat_K : ∀ x ∈ ({i2, i3} : Finset V), ∀ r ∈ ({r2, r4} : Finset V), G.Adj x r := by
      have hsub2 : R.filter (G.Adj i2) ⊆ {r2, r4} := fun r hr => by
        have hrR := (Finset.mem_filter.mp hr).1
        have ha := (Finset.mem_filter.mp hr).2
        by_cases h0 : r = r0
        · rcases hsat_r0 i2 hi2 (h0 ▸ ha.symm) with h | h <;> [exact absurd h hi2_0; exact absurd h hi2_1]
        by_cases h3 : r = r3
        · rcases hsat_r3 i2 hi2 (h3 ▸ ha.symm) with h | h <;> [exact absurd h hi2_0; exact absurd h hi2_1]
        have : r ∈ (R.erase r0).erase r3 := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h0, hrR⟩⟩
        rw [hremR_eq] at this; exact this
      have hsub3 : R.filter (G.Adj i3) ⊆ {r2, r4} := fun r hr => by
        have hrR := (Finset.mem_filter.mp hr).1
        have ha := (Finset.mem_filter.mp hr).2
        by_cases h0 : r = r0
        · rcases hsat_r0 i3 hi3 (h0 ▸ ha.symm) with h | h <;> [exact absurd h hi3_0; exact absurd h hi3_1]
        by_cases h3 : r = r3
        · rcases hsat_r3 i3 hi3 (h3 ▸ ha.symm) with h | h <;> [exact absurd h hi3_0; exact absurd h hi3_1]
        have : r ∈ (R.erase r0).erase r3 := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h0, hrR⟩⟩
        rw [hremR_eq] at this; exact this
      have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hr24, hdegI i2 hi2])
      have heq3 := Finset.eq_of_subset_of_card_le hsub3 (by rw [Finset.card_pair hr24, hdegI i3 hi3])
      intro x hx r hr
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (Finset.mem_filter.mp (heq2.symm ▸ hr)).2
      · rw [Finset.mem_singleton.mp hx']; exact (Finset.mem_filter.mp (heq3.symm ▸ hr)).2
    -- Connectedness forces an edge between `{r0, r3}` and `{r2, r4}`!
    let C1 : Finset V := {i0, r0, i1, r3}
    let C2 : Finset V := {i2, r2, i3, r4}
    have hbridge : ∃ a ∈ ({r0, r3} : Finset V), ∃ b ∈ ({r2, r4} : Finset V), G.Adj a b := by
      obtain ⟨p⟩ := hG.preconnected i0 i2
      have hfind : ∀ {u v : V} (q : G.Walk u v), u ∈ C1 → v ∉ C1 →
          ∃ a ∈ ({r0, r3} : Finset V), ∃ b ∈ ({r2, r4} : Finset V), G.Adj a b := by
        intro u v q hu hv
        induction q with
        | nil => exact absurd hu hv
        | @cons x y _ hxy q' ih =>
          by_cases hy : y ∈ C1
          · exact ih hy hv
          · have hyR_or_I : y ∈ ({i2, i3} : Finset V) ∨ y ∈ ({r2, r4} : Finset V) := by
              by_cases hyI : y ∈ I
              · left
                have h0 : y ≠ i0 := fun h => hy (by simp [C1, h])
                have h1 : y ≠ i1 := fun h => hy (by simp [C1, h])
                have : y ∈ (I.erase i0).erase i1 := Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hyI⟩⟩
                rw [hremI_eq] at this; exact this
              · right
                have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyI⟩
                have h0 : y ≠ r0 := fun h => hy (by simp [C1, h])
                have h3 : y ≠ r3 := fun h => hy (by simp [C1, h])
                have : y ∈ (R.erase r0).erase r3 := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h0, hyR⟩⟩
                rw [hremR_eq] at this; exact this
            simp only [C1, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hx0 | hx1 | hx2 | hx3
            · rw [hx0] at hxy
              rcases hyR_or_I with hyi | hyr
              · rcases Finset.mem_insert.mp hyi with hyi2 | hyi'
                · rw [hyi2] at hxy; exact absurd hxy (hI hi0 hi2 hi2_0.symm)
                · rw [Finset.mem_singleton.mp hyi'] at hxy; exact absurd hxy (hI hi0 hi3 hi3_0.symm)
              · have hm : y ∈ R.filter (G.Adj i0) :=
                  Finset.mem_filter.mpr ⟨by rcases Finset.mem_insert.mp hyr with h' | h' <;> [exact h' ▸ hr2; exact (Finset.mem_singleton.mp h' ▸ hr4)], hxy⟩
                rw [hN_i0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h | h <;> exact absurd (by simp [C1, h]) hy
            · rw [hx1] at hxy
              rcases hyR_or_I with hyi | hyr
              · rcases Finset.mem_insert.mp hyi with hyi2 | hyi'
                · rw [hyi2] at hxy
                  rcases hsat_r0 i2 hi2 hxy with h | h <;> [exact absurd h hi2_0; exact absurd h hi2_1]
                · rw [Finset.mem_singleton.mp hyi'] at hxy
                  rcases hsat_r0 i3 hi3 hxy with h | h <;> [exact absurd h hi3_0; exact absurd h hi3_1]
              · exact ⟨r0, by simp, y, hyr, hxy⟩
            · rw [hx2] at hxy
              rcases hyR_or_I with hyi | hyr
              · rcases Finset.mem_insert.mp hyi with hyi2 | hyi'
                · rw [hyi2] at hxy; exact absurd hxy (hI hi1 hi2 hi2_1.symm)
                · rw [Finset.mem_singleton.mp hyi'] at hxy; exact absurd hxy (hI hi1 hi3 hi3_1.symm)
              · have hm : y ∈ R.filter (G.Adj i1) :=
                  Finset.mem_filter.mpr ⟨by rcases Finset.mem_insert.mp hyr with h' | h' <;> [exact h' ▸ hr2; exact (Finset.mem_singleton.mp h' ▸ hr4)], hxy⟩
                rw [hN_i1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h | h <;> exact absurd (by simp [C1, h]) hy
            · rw [hx3] at hxy
              rcases hyR_or_I with hyi | hyr
              · rcases Finset.mem_insert.mp hyi with hyi2 | hyi'
                · rw [hyi2] at hxy
                  rcases hsat_r3 i2 hi2 hxy with h | h <;> [exact absurd h hi2_0; exact absurd h hi2_1]
                · rw [Finset.mem_singleton.mp hyi'] at hxy
                  rcases hsat_r3 i3 hi3 hxy with h | h <;> [exact absurd h hi3_0; exact absurd h hi3_1]
              · exact ⟨r3, by simp, y, hyr, hxy⟩
      have hi2_not : i2 ∉ C1 := by
        simp [C1, hi2_0, hi2_1, hIR i2 hi2 r0 hr0, hIR i2 hi2 r3 hr3]
      exact hfind p (by simp [C1]) hi2_not
    obtain ⟨a1, ha1, b1, hb1, hab1⟩ := hbridge
    -- Build the explicit Hamiltonian path of length 7 through the bridge edge `a1 — b1`!
    let a0 : V := if a1 = r0 then r3 else r0
    let b0 : V := if b1 = r2 then r4 else r2
    have ha0_adj_i0 : G.Adj i0 a0 := by
      dsimp only [a0]; split_ifs <;> [exact hi0r3; exact hi0r0]
    have ha0_adj_i1 : G.Adj a0 i1 := by
      dsimp only [a0]; split_ifs <;> [exact hi1r1.symm; exact hr0i1]
    have ha1_adj_i1 : G.Adj i1 a1 := by
      rcases Finset.mem_insert.mp ha1 with rfl | h'
      · exact hr0i1.symm
      · rw [Finset.mem_singleton.mp h']; exact hi1r1
    have hb1_mem : b1 ∈ ({r2, r4} : Finset V) := hb1
    have hb0_mem : b0 ∈ ({r2, r4} : Finset V) := by
      dsimp only [b0]; split_ifs <;> simp
    have hb1_adj_i2 : G.Adj b1 i2 := (hsat_K i2 (by simp) b1 hb1_mem).symm
    have hb0_adj_i2 : G.Adj i2 b0 := hsat_K i2 (by simp) b0 hb0_mem
    have hb0_adj_i3 : G.Adj b0 i3 := (hsat_K i3 (by simp) b0 hb0_mem).symm
    let p : G.Walk i0 i3 :=
      Walk.cons ha0_adj_i0 (Walk.cons ha0_adj_i1 (Walk.cons ha1_adj_i1
        (Walk.cons hab1 (Walk.cons hb1_adj_i2 (Walk.cons hb0_adj_i2
          (Walk.cons hb0_adj_i3 Walk.nil))))))
    refine ⟨i0, i3, p, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    refine ⟨?_, by simp [p, hcardV]⟩
    rw [Walk.isPath_def]
    change ([i0, a0, i1, a1, b1, i2, b0, i3] : List V).Nodup
    rcases Finset.mem_insert.mp ha1 with ha1_eq | ha1' <;>
    rcases Finset.mem_insert.mp hb1 with hb1_eq | hb1'
    · subst a1; subst b1
      simp only [a0, b0, ite_true]
      simp [hIR i0 hi0 r3 hr3, hi1_ne0.symm, hIR i0 hi0 r0 hr0, hIR i0 hi0 r2 hr2,
            hi2_0.symm, hIR i0 hi0 r4 hr4, hi3_0.symm,
            (hIR i1 hi1 r3 hr3).symm, hr3_ne0, hr2_3.symm, (hIR i2 hi2 r3 hr3).symm, hr4_3.symm, (hIR i3 hi3 r3 hr3).symm,
            hIR i1 hi1 r0 hr0, hIR i1 hi1 r2 hr2, hi2_1.symm, hIR i1 hi1 r4 hr4, hi3_1.symm,
            hr2_0.symm, (hIR i2 hi2 r0 hr0).symm, hr4_0.symm, (hIR i3 hi3 r0 hr0).symm,
            (hIR i2 hi2 r2 hr2).symm, hr24, (hIR i3 hi3 r2 hr2).symm,
            hIR i2 hi2 r4 hr4, hi23, (hIR i3 hi3 r4 hr4).symm]
    · subst a1; have hb1_eq := Finset.mem_singleton.mp hb1'; subst b1
      simp only [a0, b0, ite_true, show r4 ≠ r2 from hr24.symm, ite_false]
      simp [hIR i0 hi0 r3 hr3, hi1_ne0.symm, hIR i0 hi0 r0 hr0, hIR i0 hi0 r4 hr4,
            hi2_0.symm, hIR i0 hi0 r2 hr2, hi3_0.symm,
            (hIR i1 hi1 r3 hr3).symm, hr3_ne0, hr4_3.symm, (hIR i2 hi2 r3 hr3).symm, hr2_3.symm, (hIR i3 hi3 r3 hr3).symm,
            hIR i1 hi1 r0 hr0, hIR i1 hi1 r4 hr4, hi2_1.symm, hIR i1 hi1 r2 hr2, hi3_1.symm,
            hr4_0.symm, (hIR i2 hi2 r0 hr0).symm, hr2_0.symm, (hIR i3 hi3 r0 hr0).symm,
            (hIR i2 hi2 r4 hr4).symm, hr24.symm, (hIR i3 hi3 r4 hr4).symm,
            hIR i2 hi2 r2 hr2, hi23, (hIR i3 hi3 r2 hr2).symm]
    · have ha1_eq := Finset.mem_singleton.mp ha1'; subst a1; subst b1
      simp only [a0, b0, ite_true, show r3 ≠ r0 from hr3_ne0, ite_false]
      simp [hIR i0 hi0 r0 hr0, hi1_ne0.symm, hIR i0 hi0 r3 hr3, hIR i0 hi0 r2 hr2,
            hi2_0.symm, hIR i0 hi0 r4 hr4, hi3_0.symm,
            (hIR i1 hi1 r0 hr0).symm, hr3_ne0.symm, hr2_0.symm, (hIR i2 hi2 r0 hr0).symm, hr4_0.symm, (hIR i3 hi3 r0 hr0).symm,
            hIR i1 hi1 r3 hr3, hIR i1 hi1 r2 hr2, hi2_1.symm, hIR i1 hi1 r4 hr4, hi3_1.symm,
            hr2_3.symm, (hIR i2 hi2 r3 hr3).symm, hr4_3.symm, (hIR i3 hi3 r3 hr3).symm,
            (hIR i2 hi2 r2 hr2).symm, hr24, (hIR i3 hi3 r2 hr2).symm,
            hIR i2 hi2 r4 hr4, hi23, (hIR i3 hi3 r4 hr4).symm]
    · have ha1_eq := Finset.mem_singleton.mp ha1'; subst a1
      have hb1_eq := Finset.mem_singleton.mp hb1'; subst b1
      simp only [a0, b0, show r3 ≠ r0 from hr3_ne0, show r4 ≠ r2 from hr24.symm, ite_false]
      simp [hIR i0 hi0 r0 hr0, hi1_ne0.symm, hIR i0 hi0 r3 hr3, hIR i0 hi0 r4 hr4,
            hi2_0.symm, hIR i0 hi0 r2 hr2, hi3_0.symm,
            (hIR i1 hi1 r0 hr0).symm, hr3_ne0.symm, hr4_0.symm, (hIR i2 hi2 r0 hr0).symm, hr2_0.symm, (hIR i3 hi3 r0 hr0).symm,
            hIR i1 hi1 r3 hr3, hIR i1 hi1 r4 hr4, hi2_1.symm, hIR i1 hi1 r2 hr2, hi3_1.symm,
            hr4_3.symm, (hIR i2 hi2 r3 hr3).symm, hr2_3.symm, (hIR i3 hi3 r3 hr3).symm,
            (hIR i2 hi2 r4 hr4).symm, hr24.symm, (hIR i3 hi3 r4 hr4).symm,
            hIR i2 hi2 r2 hr2, hi23, (hIR i3 hi3 r2 hr2).symm]
  · -- **`C₈` case (`r1 ≠ r3`) — direct Hamiltonian path `i0 - r0 - i1 - r1 - i2 - r2 - i3 - r3`!**
    have hi1_in_r1 : i1 ∈ I.filter (G.Adj r1) := Finset.mem_filter.mpr ⟨hi1, hi1r1.symm⟩
    obtain ⟨i2, hi2_m, hi2_ne1, hN_r1⟩ := card_eq_two_pair (hdegR r1 hr1) hi1_in_r1
    have hi2 : i2 ∈ I := (Finset.mem_filter.mp hi2_m).1
    have hr1i2 : G.Adj r1 i2 := (Finset.mem_filter.mp hi2_m).2
    have hi2_ne0 : i2 ≠ i0 := fun he => by
      subst he
      have hm : r1 ∈ R.filter (G.Adj i2) := Finset.mem_filter.mpr ⟨hr1, hr1i2.symm⟩
      rw [hN_i0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h <;> [exact hr1_ne0 h; exact hr13 h]
    have hr1_in_i2 : r1 ∈ R.filter (G.Adj i2) := Finset.mem_filter.mpr ⟨hr1, hr1i2.symm⟩
    obtain ⟨r2, hr2_m, hr2_ne1, hN_i2⟩ := card_eq_two_pair (hdegI i2 hi2) hr1_in_i2
    have hr2 : r2 ∈ R := (Finset.mem_filter.mp hr2_m).1
    have hi2r2 : G.Adj i2 r2 := (Finset.mem_filter.mp hr2_m).2
    have hr2_ne0 : r2 ≠ r0 := fun he => by
      subst he
      have hm : i2 ∈ I.filter (G.Adj r2) := Finset.mem_filter.mpr ⟨hi2, hi2r2.symm⟩
      rw [hN_r0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h <;> [exact hi2_ne0 h; exact hi2_ne1 h]
    have hr2_ne3 : r2 ≠ r3 := fun he => by
      subst r2
      have hremI : ((I.erase i0).erase i1).erase i2 = I \ {i0, i1, i2} := by
        ext z; simp [not_or]; tauto
      have hci : (I \ {i0, i1, i2}).card = 1 := by
        rw [← hremI,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi2_ne1, Finset.mem_erase.mpr ⟨hi2_ne0, hi2⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi1_ne0, hi1⟩),
            Finset.card_erase_of_mem hi0, hI4]
      obtain ⟨i3, hi3_eq⟩ := Finset.card_eq_one.mp hci
      have hi3_m : i3 ∈ I \ {i0, i1, i2} := by rw [hi3_eq]; exact Finset.mem_singleton_self i3
      have hi3 : i3 ∈ I := (Finset.mem_sdiff.mp hi3_m).1
      have hni3 : i3 ≠ i0 ∧ i3 ≠ i1 ∧ i3 ≠ i2 := by
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hi3_m).2
      have hremR : ((R.erase r0).erase r1).erase r3 = R \ {r0, r1, r3} := by
        ext z; simp [not_or]; tauto
      have hcr : (R \ {r0, r1, r3}).card = 1 := by
        rw [← hremR,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hr13, Finset.mem_erase.mpr ⟨hr3_ne0, hr3⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr1_ne0, hr1⟩),
            Finset.card_erase_of_mem hr0, show R.card = 4 from hR4]
      obtain ⟨r4, hr4_eq⟩ := Finset.card_eq_one.mp hcr
      -- In this branch `i3` can have at most 1 neighbor in `R` (`r4`), contradicting `deg_R(i3) = 2`!
      have hsub : R.filter (G.Adj i3) ⊆ {r4} := fun t ht => by
        have htR := (Finset.mem_filter.mp ht).1
        have ha := (Finset.mem_filter.mp ht).2
        by_cases h0 : t = r0
        · have hm : i3 ∈ I.filter (G.Adj r0) := Finset.mem_filter.mpr ⟨hi3, h0 ▸ ha.symm⟩
          rw [hN_r0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h <;> [exact absurd h hni3.1; exact absurd h hni3.2.1]
        by_cases h1 : t = r1
        · have hm : i3 ∈ I.filter (G.Adj r1) := Finset.mem_filter.mpr ⟨hi3, h1 ▸ ha.symm⟩
          rw [hN_r1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h <;> [exact absurd h hni3.2.1; exact absurd h hni3.2.2]
        by_cases h3 : t = r3
        · -- `r3` is saturated by `{i0, i2}`!
          have hsub3 : ({i0, i2} : Finset V) ⊆ I.filter (G.Adj r3) := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨hi0, hi0r3.symm⟩
            · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hi2, hi2r2.symm⟩
          have heq3 := Finset.eq_of_subset_of_card_le hsub3
            (by rw [Finset.card_pair hi2_ne0.symm, hdegR r3 hr3])
          have hm : i3 ∈ ({i0, i2} : Finset V) :=
            heq3 ▸ Finset.mem_filter.mpr ⟨hi3, h3 ▸ ha.symm⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h <;> [exact absurd h hni3.1; exact absurd h hni3.2.2]
        have : t ∈ R \ {r0, r1, r3} := Finset.mem_sdiff.mpr ⟨htR, by simp [h0, h1, h3]⟩
        rwa [hr4_eq] at this
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton, hdegI i3 hi3] at hle; omega
    -- Now `r0, r1, r2, r3` are all distinct, and `i3` is the unique remaining vertex of `I`!
    have hi2_in_r2 : i2 ∈ I.filter (G.Adj r2) := Finset.mem_filter.mpr ⟨hi2, hi2r2.symm⟩
    obtain ⟨i3, hi3_m, hi3_ne2, hN_r2⟩ := card_eq_two_pair (hdegR r2 hr2) hi2_in_r2
    have hi3 : i3 ∈ I := (Finset.mem_filter.mp hi3_m).1
    have hr2i3 : G.Adj r2 i3 := (Finset.mem_filter.mp hi3_m).2
    have hi3_ne0 : i3 ≠ i0 := fun he => by
      subst he
      have hm : r2 ∈ R.filter (G.Adj i3) := Finset.mem_filter.mpr ⟨hr2, hr2i3.symm⟩
      rw [hN_i0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h <;> [exact hr2_ne0 h; exact hr2_ne3 h]
    have hi3_ne1 : i3 ≠ i1 := fun he => by
      subst he
      have hm : r2 ∈ R.filter (G.Adj i3) := Finset.mem_filter.mpr ⟨hr2, hr2i3.symm⟩
      rw [hN_i1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h <;> [exact hr2_ne0 h; exact hr2_ne1 h]
    have hi3r3 : G.Adj i3 r3 := by
      have hsub : R.filter (G.Adj i3) ⊆ {r2, r3} := fun t ht => by
        have htR := (Finset.mem_filter.mp ht).1
        have ha := (Finset.mem_filter.mp ht).2
        by_cases h0 : t = r0
        · have hm : i3 ∈ I.filter (G.Adj r0) := Finset.mem_filter.mpr ⟨hi3, h0 ▸ ha.symm⟩
          rw [hN_r0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h <;> [exact absurd h hi3_ne0; exact absurd h hi3_ne1]
        by_cases h1 : t = r1
        · have hm : i3 ∈ I.filter (G.Adj r1) := Finset.mem_filter.mpr ⟨hi3, h1 ▸ ha.symm⟩
          rw [hN_r1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h <;> [exact absurd h hi3_ne1; exact absurd h hi3_ne2]
        have hR_eq : R = {r0, r1, r2, r3} := by
          have hsubR : ({r0, r1, r2, r3} : Finset V) ⊆ R := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          have hnd : ([r0, r1, r2, r3] : List V).Nodup := by
            simp [hr1_ne0.symm, hr2_ne0.symm, hr3_ne0.symm, hr2_ne1.symm, hr13, hr2_ne3]
          have hc : ({r0, r1, r2, r3} : Finset V).card = 4 := by
            simpa [List.toFinset_cons] using List.toFinset_card_of_nodup hnd
          exact (Finset.eq_of_subset_of_card_le hsubR (by rw [hc, show R.card = 4 from hR4])).symm
        rw [hR_eq] at htR; simp only [Finset.mem_insert, Finset.mem_singleton] at htR
        rcases htR with rfl | rfl | rfl | rfl
        · exact absurd rfl h0
        · exact absurd rfl h1
        · simp
        · simp
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hr2_ne3, hdegI i3 hi3])
      exact (Finset.mem_filter.mp (heq.symm ▸ (by simp : r3 ∈ ({r2, r3} : Finset V)))).2
    let p : G.Walk i0 r3 :=
      Walk.cons hi0r0 (Walk.cons hr0i1 (Walk.cons hi1r1
        (Walk.cons hr1i2 (Walk.cons hi2r2 (Walk.cons hr2i3
          (Walk.cons hi3r3 Walk.nil))))))
    refine ⟨i0, r3, p, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    refine ⟨?_, by simp [p, hcardV]⟩
    rw [Walk.isPath_def]
    change ([i0, r0, i1, r1, i2, r2, i3, r3] : List V).Nodup
    simp [hIR i0 hi0 r0 hr0, hi1_ne0.symm, hIR i0 hi0 r1 hr1, hi2_ne0.symm,
          hIR i0 hi0 r2 hr2, hi3_ne0.symm, hIR i0 hi0 r3 hr3,
          (hIR i1 hi1 r0 hr0).symm, hr1_ne0.symm, (hIR i2 hi2 r0 hr0).symm,
          hr2_ne0.symm, (hIR i3 hi3 r0 hr0).symm, hr3_ne0.symm,
          hIR i1 hi1 r1 hr1, hi2_ne1.symm, hIR i1 hi1 r2 hr2, hi3_ne1.symm, hIR i1 hi1 r3 hr3,
          (hIR i2 hi2 r1 hr1).symm, hr2_ne1.symm, (hIR i3 hi3 r1 hr1).symm, hr13,
          hIR i2 hi2 r2 hr2, hi3_ne2.symm, hIR i2 hi2 r3 hr3,
          (hIR i3 hi3 r2 hr2).symm, hr2_ne3, hIR i3 hi3 r3 hr3]

end ProofGen.Conjecture199.Kappa2Tree4R4Deg2
