import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL9Close

/-!
# WOWII Conjecture 199 — Zero-Normalization Closure of `Cone G`, `r = 3` Short Slice (Module #122)

Combines Module #119 (`lemma13_r3_only_len9`, eliminating `L = 6, 7, 8`) and
Module #121 (`cone_r3_L9_impossible`, eliminating `L = 9`) into a **single
zero-normalization theorem** `cone_r3_short_impossible`:

Given ANY longest cycle `cyc : Fin L → V` in a graph `G` with:
- connected off-cycle component `H` (nonempty, disjoint from `cyc`),
- `|AttSet G cyc H| = 3`,
- short-segment regime (`∀ a b, IsNextAtt a b → fdist a b ≤ 3`),
- single off-cycle component (`hsingle`),
- `1`-toughness (`NotInK G`),
- a universal attachment `cyc i0` (adjacent to all `cyc i`, `i ≠ i0`, and all `H`),
- `deg_{G - {cyc i0}}(cyc i) ≥ 2` for all `i ≠ i0`, and
- `G - {cyc i0, cyc i}` connected for all `i ≠ i0`,

we derive **`False` unconditionally**!

The proof derives `deg ≥ 3` on every cycle vertex (inserting `cyc i0` for
`i ≠ i0`, and taking `{cyc (cSucc i0), cyc (cPred i0), h}` for `i = i0`),
collapses `L` to `9` via #119, shifts `i0` to `0 : Fin 9`, pins
`AttSet = {0, 3, 6}` from `fdist = 3` on all consecutive attachment pairs,
and closes via #121.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeR3Short

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma13Count
open ProofGen.Conjecture199.BJCompLemma13NoL8
open ProofGen.Conjecture199.BJLemmaVConeL9Close
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Helper:** in `Fin 9`, any 3-element subset containing `0` whose
consecutive pairs (in cyclic order) all have `fdist = 3` is `{0, 3, 6}`. -/
private theorem attSet_fin9_eq_036 {G : SimpleGraph V} {H : Finset V}
    {cyc : Fin 9 → V}
    (h0 : (0 : Fin 9) ∈ AttSet G cyc H)
    (hcard : (AttSet G cyc H).card = 3)
    (hf3 : ∀ a b : Fin 9, IsNextAtt G cyc H a b → fdist a b = 3) :
    AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)) := by
  classical
  have h1_not : (1 : Fin 9) ∉ AttSet G cyc H := by
    intro h1
    have hnext : IsNextAtt G cyc H 0 1 := by
      refine ⟨mem_AttSet.mp h0, mem_AttSet.mp h1, by decide, ?_⟩
      intro k _ hk0
      have : ∀ x : Fin 9, x ≠ 0 → fdist (0 : Fin 9) 1 ≤ fdist 0 x := by decide
      exact this k hk0
    have := hf3 0 1 hnext
    exact absurd this (by decide)
  have h2_not : (2 : Fin 9) ∉ AttSet G cyc H := by
    intro h2
    have hnext : IsNextAtt G cyc H 0 2 := by
      refine ⟨mem_AttSet.mp h0, mem_AttSet.mp h2, by decide, ?_⟩
      intro k hka hk0
      by_cases h1 : k = 1
      · subst h1; exact (h1_not (mem_AttSet.mpr hka)).elim
      · have : ∀ x : Fin 9, x ≠ 0 → x ≠ 1 → fdist (0 : Fin 9) 2 ≤ fdist 0 x := by decide
        exact this k hk0 h1
    have := hf3 0 2 hnext
    exact absurd this (by decide)
  have h8_not : (8 : Fin 9) ∉ AttSet G cyc H := by
    intro h8
    have hnext : IsNextAtt G cyc H 8 0 := by
      refine ⟨mem_AttSet.mp h8, mem_AttSet.mp h0, by decide, ?_⟩
      intro k _ hk8
      have : ∀ x : Fin 9, x ≠ 8 → fdist (8 : Fin 9) 0 ≤ fdist 8 x := by decide
      exact this k hk8
    have := hf3 8 0 hnext
    exact absurd this (by decide)
  have h7_not : (7 : Fin 9) ∉ AttSet G cyc H := by
    intro h7
    have hnext : IsNextAtt G cyc H 7 0 := by
      refine ⟨mem_AttSet.mp h7, mem_AttSet.mp h0, by decide, ?_⟩
      intro k hka hk7
      by_cases h8 : k = 8
      · subst h8; exact (h8_not (mem_AttSet.mpr hka)).elim
      · have : ∀ x : Fin 9, x ≠ 7 → x ≠ 8 → fdist (7 : Fin 9) 0 ≤ fdist 7 x := by decide
        exact this k hk7 h8
    have := hf3 7 0 hnext
    exact absurd this (by decide)
  -- The remaining two elements of `AttSet G cyc H \ {0}` lie in `{3, 4, 5, 6}`.
  have hsub4 : AttSet G cyc H \ {0} ⊆ ({3, 4, 5, 6} : Finset (Fin 9)) := by
    intro k hk
    have hkA : k ∈ AttSet G cyc H := (Finset.mem_sdiff.mp hk).1
    have hk0 : k ≠ 0 := by simpa using (Finset.mem_sdiff.mp hk).2
    fin_cases k
    · exact (hk0 rfl).elim
    · exact (h1_not hkA).elim
    · exact (h2_not hkA).elim
    · decide
    · decide
    · decide
    · decide
    · exact (h7_not hkA).elim
    · exact (h8_not hkA).elim
  have hcard2 : (AttSet G cyc H \ {0}).card = 2 := by
    have hsub0 : ({0} : Finset (Fin 9)) ⊆ AttSet G cyc H := Finset.singleton_subset_iff.mpr h0
    rw [Finset.card_sdiff_of_subset hsub0, hcard, Finset.card_singleton]
  -- `3 ∈ AttSet` (otherwise the minimum nonzero element is `4` or `5`, giving `fdist 0 b ≥ 4`).
  have h3_in : (3 : Fin 9) ∈ AttSet G cyc H := by
    by_contra h3
    have hsub3 : AttSet G cyc H \ {0} ⊆ ({4, 5, 6} : Finset (Fin 9)) := by
      intro k hk
      have := hsub4 hk
      have hk3 : k ≠ 3 := fun he => h3 (he ▸ (Finset.mem_sdiff.mp hk).1)
      fin_cases k <;> simp_all
    by_cases h4 : (4 : Fin 9) ∈ AttSet G cyc H
    · have hnext : IsNextAtt G cyc H 0 4 := by
        refine ⟨mem_AttSet.mp h0, mem_AttSet.mp h4, by decide, ?_⟩
        intro k hka hk0
        have hm := hsub3 (Finset.mem_sdiff.mpr ⟨mem_AttSet.mpr hka, by simpa⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> decide
      exact absurd (hf3 0 4 hnext) (by decide)
    · have hsub2 : AttSet G cyc H \ {0} ⊆ ({5, 6} : Finset (Fin 9)) := by
        intro k hk
        have := hsub3 hk
        have hk4 : k ≠ 4 := fun he => h4 (he ▸ (Finset.mem_sdiff.mp hk).1)
        fin_cases k <;> simp_all
      have h5 : (5 : Fin 9) ∈ AttSet G cyc H := by
        have hEq : AttSet G cyc H \ {0} = ({5, 6} : Finset (Fin 9)) :=
          Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard2]; decide)
        exact (Finset.mem_sdiff.mp (hEq.symm ▸ (by decide : (5 : Fin 9) ∈ ({5, 6} : Finset (Fin 9))))).1
      have hnext : IsNextAtt G cyc H 0 5 := by
        refine ⟨mem_AttSet.mp h0, mem_AttSet.mp h5, by decide, ?_⟩
        intro k hka hk0
        have hm := hsub2 (Finset.mem_sdiff.mpr ⟨mem_AttSet.mpr hka, by simpa⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> decide
      exact absurd (hf3 0 5 hnext) (by decide)
  -- Symmetrically, `6 ∈ AttSet` (otherwise `AttSet \ {0, 3} ⊆ {4, 5}`, giving `fdist b 0 ≥ 4`).
  have h6_in : (6 : Fin 9) ∈ AttSet G cyc H := by
    by_contra h6
    have hsub : AttSet G cyc H \ {0, 3} ⊆ ({4, 5} : Finset (Fin 9)) := by
      intro k hk
      have hkA : k ∈ AttSet G cyc H := (Finset.mem_sdiff.mp hk).1
      have hk_ne : k ≠ 0 ∧ k ≠ 3 := by simpa [not_or] using (Finset.mem_sdiff.mp hk).2
      have hm := hsub4 (Finset.mem_sdiff.mpr ⟨hkA, by simp [hk_ne.1]⟩)
      have hk6 : k ≠ 6 := fun he => h6 (he ▸ hkA)
      fin_cases k <;> simp_all
    by_cases h5 : (5 : Fin 9) ∈ AttSet G cyc H
    · have hnext : IsNextAtt G cyc H 5 0 := by
        refine ⟨mem_AttSet.mp h5, mem_AttSet.mp h0, by decide, ?_⟩
        intro k hka hk5
        by_cases hk0 : k = 0
        · subst hk0; exact le_refl _
        · by_cases hk3 : k = 3
          · subst hk3; decide
          · have hm := hsub (Finset.mem_sdiff.mpr ⟨mem_AttSet.mpr hka, by simp [hk0, hk3]⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> [decide; exact (hk5 rfl).elim]
      exact absurd (hf3 5 0 hnext) (by decide)
    · have hcard1 : (AttSet G cyc H \ {0, 3}).card = 1 := by
        have hsub03 : ({0, 3} : Finset (Fin 9)) ⊆ AttSet G cyc H := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [Finset.card_sdiff_of_subset hsub03, hcard, Finset.card_pair (by decide)]
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (AttSet G cyc H \ {0, 3}).card)
      have hk4 : k = 4 := by
        have hm := hsub hk
        have hk5 : k ≠ 5 := fun he => h5 (he ▸ (Finset.mem_sdiff.mp hk).1)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.resolve_right hk5
      subst hk4
      have h4A : (4 : Fin 9) ∈ AttSet G cyc H := (Finset.mem_sdiff.mp hk).1
      have hnext : IsNextAtt G cyc H 4 0 := by
        refine ⟨mem_AttSet.mp h4A, mem_AttSet.mp h0, by decide, ?_⟩
        intro j hja hj4
        by_cases hj0 : j = 0
        · subst hj0; exact le_refl _
        · by_cases hj3 : j = 3
          · subst hj3; decide
          · have hm := hsub (Finset.mem_sdiff.mpr ⟨mem_AttSet.mpr hja, by simp [hj0, hj3]⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact (hj4 rfl).elim
            · exact (h5 (mem_AttSet.mpr hja)).elim
      exact absurd (hf3 4 0 hnext) (by decide)
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hcard]; decide

/-- **ZERO-NORMALIZATION CLOSURE OF `Cone G`, `r = 3` SHORT-SEGMENT SLICE (Module #122):**
Combines #112 (`L = 6`), #116 (`L = 7`), #119 (`L = 8`), #120–#121 (`L = 9`)
into one unconditional theorem requiring NO pre-shifted `cyc` and NO `L = 9` assumption! -/
theorem cone_r3_short_impossible {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {i0 : Fin L} (hi0A : i0 ∈ AttSet G cyc H)
    (huniv_cyc : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (huniv_H : ∀ h ∈ H, G.Adj (cyc i0) h)
    (hdeg2_minus_i0 : ∀ i : Fin L, i ≠ i0 →
      ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc i0 ∧ G.Adj (cyc i) y)
    (hconn_m2 : ∀ i : Fin L, i ≠ i0 →
      (G.induce (({cyc i0, cyc i} : Finset V) : Set V)ᶜ).Connected) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL_ge6 : 6 ≤ L := (lemma13_cycle_bounds_r3 hmax hconn hdisj hr hshort).1
  -- Step 1: Derive `deg ≥ 3` on every cycle vertex from `hdeg2_minus_i0` + universality of `cyc i0`.
  have hdeg3 : ∀ i : Fin L, ∃ S : Finset V, 3 ≤ S.card ∧ ∀ y ∈ S, G.Adj (cyc i) y := by
    intro i
    by_cases hi : i = i0
    · subst hi
      obtain ⟨h0, hh0⟩ := hHne
      refine ⟨{cyc (cSucc i), cyc (cPred i), h0}, ?_, ?_⟩
      · have hne_sp : cSucc i ≠ cPred i := by
          intro he
          have hv : (i.val + 1) % L = (i.val + L - 1) % L := congrArg Fin.val he
          have hiL := i.isLt
          by_cases h0' : i.val = 0
          · rw [h0', Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < L),
                Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hv; omega
          · by_cases htop : i.val + 1 = L
            · rw [htop, Nat.mod_self, show i.val + L - 1 = (i.val - 1) + L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < L)] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L),
                  show i.val + L - 1 = (i.val - 1) + L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < L)] at hv; omega
        rw [Finset.card_insert_of_notMem (by
              simp [hcyc.ne hne_sp, (hdisj h0 hh0 (cSucc i)).symm]),
            Finset.card_insert_of_notMem (by simp [(hdisj h0 hh0 (cPred i)).symm]),
            Finset.card_singleton]
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hmax.1.2.2 i
        · simpa [cSucc_cPred] using (hmax.1.2.2 (cPred i)).symm
        · exact huniv_H _ hh0
    · obtain ⟨S, hScard, hS⟩ := hdeg2_minus_i0 i hi
      have hi0_notS : cyc i0 ∉ S := fun hm => (hS (cyc i0) hm).1 rfl
      refine ⟨insert (cyc i0) S, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi0_notS]; omega
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact (huniv_cyc i hi).symm
        · exact (hS y hyS).2
  -- Step 2: Collapse `L` to `9` and force every consecutive attachment pair to have `fdist = 3` (#119).
  obtain ⟨hL9, _, hf3⟩ :=
    lemma13_r3_only_len9 hmax hconn hdisj hHne hr hshort hsingle htough hdeg3
  subst hL9
  -- Step 3: Shift `cyc` so `i0` lands at `0 : Fin 9`.
  let cyc' : Fin 9 → V := fun i => cyc (i0 + i)
  have hmax' : IsLongestCycle G 9 cyc' := by
    refine ⟨⟨hmax.1.1, fun x y h => add_left_cancel (hmax.1.2.1 h), fun i => ?_⟩, hmax.2⟩
    have hc : cSucc (i0 + i) = i0 + cSucc i := by
      apply Fin.ext
      change ((i0.val + i.val) % 9 + 1) % 9 = (i0.val + (i.val + 1) % 9) % 9
      omega
    simpa [cyc', hc] using hmax.1.2.2 (i0 + i)
  have hdisj' : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc' i := fun x hx i => hdisj x hx (i0 + i)
  have huniv0' : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc' 0) (cyc' i) := by
    intro i hi
    simpa [cyc'] using huniv_cyc (i0 + i) (by simpa using hi)
  have hunivH' : ∀ h ∈ H, G.Adj (cyc' 0) h := fun h hh => by simpa [cyc'] using huniv_H h hh
  have hsingle' : ∀ y : V, y ∉ H → ∃ t : Fin 9, cyc' t = y := by
    intro y hy
    obtain ⟨t, ht⟩ := hsingle y hy
    exact ⟨t - i0, by simp [cyc', ht]⟩
  have hatt_shift : ∀ i : Fin 9, i ∈ AttSet G cyc' H ↔ i0 + i ∈ AttSet G cyc H := by
    intro i; simp [mem_AttSet, AttIdx, cyc']
  have h0A' : (0 : Fin 9) ∈ AttSet G cyc' H := (hatt_shift 0).mpr (by simpa using hi0A)
  have hcard' : (AttSet G cyc' H).card = 3 := by
    have hbij : AttSet G cyc' H = (AttSet G cyc H).image (· - i0) := by
      ext i; simp only [Finset.mem_image, hatt_shift]
      constructor
      · intro hi; exact ⟨i0 + i, hi, by simp⟩
      · rintro ⟨j, hj, rfl⟩; simpa using hj
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by simpa using congrArg (· + i0) h), hr]
  have hfdist_add : ∀ x y : Fin 9, fdist (i0 + x) (i0 + y) = fdist x y := fun x y =>
    (by decide : ∀ a x y : Fin 9, fdist (a + x) (a + y) = fdist x y) i0 x y
  have hf3' : ∀ a b : Fin 9, IsNextAtt G cyc' H a b → fdist a b = 3 := by
    intro a b hnext
    have hnext_orig : IsNextAtt G cyc H (i0 + a) (i0 + b) := by
      refine ⟨mem_AttSet.mp ((hatt_shift a).mp (mem_AttSet.mpr hnext.att_a)),
              mem_AttSet.mp ((hatt_shift b).mp (mem_AttSet.mpr hnext.att_b)),
              fun h => hnext.ne (add_left_cancel h), ?_⟩
      intro k hk hka
      have e1 := hfdist_add a (k - i0)
      have e2 := hfdist_add a b
      rw [show i0 + (k - i0) = k by simp] at e1
      rw [e1, e2]
      exact hnext.min
        (mem_AttSet.mp ((hatt_shift (k - i0)).mpr (by simpa using mem_AttSet.mpr hk)))
        (fun he => hka (by rw [← he]; simp))
    rw [← hfdist_add a b]
    exact hf3 (i0 + a) (i0 + b) hnext_orig
  have hA' : AttSet G cyc' H = ({0, 3, 6} : Finset (Fin 9)) :=
    attSet_fin9_eq_036 h0A' hcard' hf3'
  have hdeg2_1' : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc' 0 ∧ G.Adj (cyc' 1) y := by
    simpa [cyc'] using hdeg2_minus_i0 (i0 + 1) (by simp)
  have hdeg2_8' : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc' 0 ∧ G.Adj (cyc' 8) y := by
    simpa [cyc'] using hdeg2_minus_i0 (i0 + 8) (by simp)
  have hconn_m03' : (G.induce (({cyc' 0, cyc' 3} : Finset V) : Set V)ᶜ).Connected := by
    change (G.induce (({cyc (i0 + 0), cyc (i0 + 3)} : Finset V) : Set V)ᶜ).Connected
    rw [add_zero]
    exact hconn_m2 (i0 + 3) (by simp)
  have hconn_m06' : (G.induce (({cyc' 0, cyc' 6} : Finset V) : Set V)ᶜ).Connected := by
    change (G.induce (({cyc (i0 + 0), cyc (i0 + 6)} : Finset V) : Set V)ᶜ).Connected
    rw [add_zero]
    exact hconn_m2 (i0 + 6) (by simp)
  exact cone_r3_L9_impossible hmax' hconn hdisj' hHne huniv0' hunivH' hA' hsingle'
    htough hdeg2_1' hdeg2_8' hconn_m03' hconn_m06'

end ProofGen.Conjecture199.BJLemmaVConeR3Short