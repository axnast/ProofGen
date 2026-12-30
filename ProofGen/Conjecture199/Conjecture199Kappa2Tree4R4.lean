import ProofGen.Conjecture199.Conjecture199Kappa2Tree4R4Deg2
import ProofGen.Conjecture199.Conjecture199BJCompGlobal

/-!
# WOWII Conjecture 199 — A.1: Unconditional Closure of `|I| = 4, |R| = 4` (`n = 8, α = 4`) (Module #264)

Combines **Module #258** (`priv_diff_sum_le_two_of_adj`, `nbr_card_one_of_adj_deg_one`),
**Module #259** (`adj_of_deg3_ne_nbrs_indep4`),
**Module #260** (`deg3_unique_miss_indep4`, `deg3_adj_of_hits_miss_and_deg_ge_two`), and
**Module #262** (`hamPath_of_indep4_compl4_deg_le_two`) to **completely and unconditionally
close ALL `2`-connected graphs with `TreeLe G 4`, `|I| = 4`, `|V \ I| = 4` (`|V| = 8`)**:

- **`hamPath_of_indep4_compl4_has_deg3`**: closes the case `∃ r0 ∈ R, |N_I(r0)| = 3`.
- **`hamPath_of_indep4_compl4_kappa2_tree4`**: unconditionally closes **ALL** `|I| = 4, |R| = 4`.
- **`non_traceable_kappa2_tree4_bounds_n9`**: every non-traceable `2`-connected graph
  with `TreeLe G 4` now satisfies **`9 ≤ Fintype.card V`** (and `4 ≤ G.indepNum`,
  `4 ≤ Fintype.card V - G.indepNum`, `5 * G.indepNum ≤ 3 * Fintype.card V`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4R4

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4R3
open ProofGen.Conjecture199.Kappa2Tree4MaxIndep
open ProofGen.Conjecture199.Kappa2Tree4NbrCover
open ProofGen.Conjecture199.Kappa2Tree4Deg3Dom
open ProofGen.Conjecture199.Kappa2Tree4R4Deg2
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJLemmaVConeKappa2

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma ham8 {G : SimpleGraph V} (hcardV : Fintype.card V = 8)
    {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4)
    (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v7)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  let p : G.Walk v0 v7 :=
    Walk.cons e0 (Walk.cons e1 (Walk.cons e2 (Walk.cons e3
      (Walk.cons e4 (Walk.cons e5 (Walk.cons e6 Walk.nil))))))
  refine ⟨v0, v7, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  exact ⟨by rw [Walk.isPath_def]; exact hnd, by simp [p, hcardV]⟩

private lemma not_cut1_pair {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    {c u v w : V} (huc : u ≠ c) (hwc : w ≠ c)
    (hnu : ∀ x, G.Adj u x → x = v ∨ x = c)
    (hnv : ∀ x, G.Adj v x → x = u ∨ x = c)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    False := by
  have hconn : (G.induce (({c} : Finset V) : Set V)ᶜ).Connected :=
    sepGe_of_vertexConnectivity hG rfl {c} (by rw [Finset.card_singleton]; omega)
  obtain ⟨p⟩ := hconn.preconnected ⟨u, by simp [huc]⟩ ⟨w, by simp [hwc]⟩
  have hstay : ∀ {a b : ↥((({c} : Finset V) : Set V)ᶜ)}
      (q : (G.induce (({c} : Finset V) : Set V)ᶜ).Walk a b),
      (a.val = u ∨ a.val = v) → (b.val = u ∨ b.val = v) := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons x y _ hxy _ ih =>
      apply ih
      rcases ha with hxu | hxv
      · rcases hnu y.val (hxu ▸ hxy) with hy | hy
        · exact Or.inr hy
        · exact absurd hy (by simpa using y.property)
      · rcases hnv y.val (hxv ▸ hxy) with hy | hy
        · exact Or.inl hy
        · exact absurd hy (by simpa using y.property)
  rcases hstay p (Or.inl rfl) with h | h <;> [exact hwu h; exact hwv h]

private lemma nodup_of_mem_iff_of_length {l1 l2 : List V}
    (hnd2 : l2.Nodup) (hlen : l1.length = l2.length)
    (hiff : ∀ z, z ∈ l1 ↔ z ∈ l2) : l1.Nodup := by
  have heq : l1.toFinset = l2.toFinset := by
    ext z; simp only [List.mem_toFinset]; exact hiff z
  have hcard : l1.dedup.length = l1.length := by
    have h1 : l1.toFinset.card = l1.dedup.length := by
      rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup l1)]
    rw [← h1, heq, List.toFinset_card_of_nodup hnd2, hlen]
  have hdedup : l1.dedup = l1 := (List.dedup_sublist l1).eq_of_length hcard
  rw [← hdedup]; exact List.nodup_dedup l1

/-- When `|I| = 4`, `|V \ I| = 4`, `I` is a maximum independent set under `TreeLe G 4`,
`G` is `2`-connected, and some `r0 ∈ V \ I` has `|N_I(r0)| = 3`, `G` has an explicit
Hamiltonian path of length `7`. -/
theorem hamPath_of_indep4_compl4_has_deg3 {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI4 : I.card = 4) (hmaxI : I.card = G.indepNum)
    (hR4 : (Finset.univ \ I).card = 4)
    {r0 : V} (hr0R : r0 ∈ Finset.univ \ I)
    (hr0_3 : open Classical in (I.filter (G.Adj r0)).card = 3) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let R : Finset V := Finset.univ \ I
  have hcardV : Fintype.card V = 8 := by
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ I)
    rw [Finset.card_univ, hI4] at h
    have hRc : R.card = 4 := hR4; omega
  have hIR : ∀ x ∈ I, ∀ r ∈ R, x ≠ r := fun x hx r hr h =>
    (Finset.mem_sdiff.mp hr).2 (h ▸ hx)
  have hdegI_ge : ∀ y ∈ I, 2 ≤ (R.filter (G.Adj y)).card := fun y hy => by
    obtain ⟨S, hScard, hS⟩ := deg_ge_two_of_kappa_ge_two hG hκ2 (by omega) y
    have hsub : S ⊆ R.filter (G.Adj y) := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzI =>
        hI hy hzI (G.ne_of_adj (hS z hz)) (hS z hz)⟩, hS z hz⟩
    exact hScard.trans (Finset.card_le_card hsub)
  have hdegR_bd : ∀ r ∈ R, 1 ≤ (I.filter (G.Adj r)).card ∧ (I.filter (G.Adj r)).card ≤ 3 :=
    fun r hr => max_indep_compl_nbr_bounds htree hI hmaxI (Finset.mem_sdiff.mp hr).2
  -- Unique vertex `x ∈ I` missed by `r0`.
  obtain ⟨x, hxI, hnr0x, hall0⟩ := deg3_unique_miss_indep4 hI4 hr0_3
  have hr0_notI : r0 ∉ I := (Finset.mem_sdiff.mp hr0R).2
  -- `x` has `≥ 2` neighbors in `R.erase r0`: pick `r1 ≠ r2`.
  have hx_nbr_sub : R.filter (G.Adj x) ⊆ R.erase r0 := fun r hr =>
    Finset.mem_erase.mpr ⟨fun he => hnr0x (he ▸ (Finset.mem_filter.mp hr).2.symm),
      (Finset.mem_filter.mp hr).1⟩
  have h2_x : 2 ≤ (R.filter (G.Adj x)).card := hdegI_ge x hxI
  obtain ⟨r1_raw, hr1_raw_m⟩ := Finset.card_pos.mp (by omega : 0 < (R.filter (G.Adj x)).card)
  obtain ⟨r2_raw, hr2_raw_m⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hr1_raw_m]; omega : 0 < ((R.filter (G.Adj x)).erase r1_raw).card)
  have hr2_raw_ne1 : r2_raw ≠ r1_raw := Finset.ne_of_mem_erase hr2_raw_m
  have hr2_raw_f : r2_raw ∈ R.filter (G.Adj x) := Finset.mem_of_mem_erase hr2_raw_m
  -- At least one of `r1_raw, r2_raw` has `|N_I| ≥ 2` (else `r3` hits `{a, b, c}`, `r3 ≁ x`, and #258 disconnects `{x, r1_raw, r2_raw}`!).
  have hex_ge2 : ∃ r1 ∈ R, r1 ≠ r0 ∧ G.Adj r1 x ∧ 2 ≤ (I.filter (G.Adj r1)).card := by
    by_contra hnot; push Not at hnot
    have h1_eq1 : (I.filter (G.Adj r1_raw)).card = 1 := by
      have h1R := (Finset.mem_filter.mp hr1_raw_m).1
      have h1ne0 : r1_raw ≠ r0 := Finset.ne_of_mem_erase (hx_nbr_sub hr1_raw_m)
      have h1a := (Finset.mem_filter.mp hr1_raw_m).2.symm
      have hlo := (hdegR_bd r1_raw h1R).1
      have hlt := hnot r1_raw h1R h1ne0 h1a; omega
    have h2_eq1 : (I.filter (G.Adj r2_raw)).card = 1 := by
      have h2R := (Finset.mem_filter.mp hr2_raw_f).1
      have h2ne0 : r2_raw ≠ r0 := Finset.ne_of_mem_erase (hx_nbr_sub hr2_raw_f)
      have h2a := (Finset.mem_filter.mp hr2_raw_f).2.symm
      have hlo := (hdegR_bd r2_raw h2R).1
      have hlt := hnot r2_raw h2R h2ne0 h2a; omega
    have h1R := (Finset.mem_filter.mp hr1_raw_m).1
    have h2R := (Finset.mem_filter.mp hr2_raw_f).1
    have h1ne0 : r1_raw ≠ r0 := Finset.ne_of_mem_erase (hx_nbr_sub hr1_raw_m)
    have h2ne0 : r2_raw ≠ r0 := Finset.ne_of_mem_erase (hx_nbr_sub hr2_raw_f)
    have h1a := (Finset.mem_filter.mp hr1_raw_m).2.symm
    have h2a := (Finset.mem_filter.mp hr2_raw_f).2.symm
    have huniq1 : ∀ z ∈ I, G.Adj r1_raw z → z = x := fun z hz ha => by
      have heq : I.filter (G.Adj r1_raw) = {x} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hxI, h1a⟩))
          (by rw [Finset.card_singleton, h1_eq1])).symm
      have hm : z ∈ ({x} : Finset V) := heq ▸ Finset.mem_filter.mpr ⟨hz, ha⟩
      exact Finset.mem_singleton.mp hm
    have huniq2 : ∀ z ∈ I, G.Adj r2_raw z → z = x := fun z hz ha => by
      have heq : I.filter (G.Adj r2_raw) = {x} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hxI, h2a⟩))
          (by rw [Finset.card_singleton, h2_eq1])).symm
      have hm : z ∈ ({x} : Finset V) := heq ▸ Finset.mem_filter.mpr ⟨hz, ha⟩
      exact Finset.mem_singleton.mp hm
    -- Neither `r1_raw` nor `r2_raw` is adjacent to `r0` (by #258).
    have hn10 : ¬ G.Adj r1_raw r0 := fun hadj => by
      have := nbr_card_one_of_adj_deg_one htree hI hmaxI hadj (Finset.mem_sdiff.mp h1R).2
        hr0_notI hxI h1a hnr0x huniq1
      omega
    have hn20 : ¬ G.Adj r2_raw r0 := fun hadj => by
      have := nbr_card_one_of_adj_deg_one htree hI hmaxI hadj (Finset.mem_sdiff.mp h2R).2
        hr0_notI hxI h2a hnr0x huniq2
      omega
    -- Remaining `r3 ∈ R \ {r0, r1_raw, r2_raw}` must hit ALL 3 vertices of `I.erase x`!
    have hremR_c : (((R.erase r0).erase r1_raw).erase r2_raw).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr2_raw_ne1, Finset.mem_erase.mpr ⟨h2ne0, h2R⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1ne0, h1R⟩),
          Finset.card_erase_of_mem hr0R, show R.card = 4 from hR4]
    obtain ⟨r3, hr3_eq⟩ := Finset.card_eq_one.mp hremR_c
    have hr3_m : r3 ∈ ((R.erase r0).erase r1_raw).erase r2_raw := by rw [hr3_eq]; simp
    have hr3R : r3 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr3_m))
    have h3ne2 : r3 ≠ r2_raw := Finset.ne_of_mem_erase hr3_m
    have h3ne1 : r3 ≠ r1_raw := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr3_m)
    have h3ne0 : r3 ≠ r0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr3_m))
    have hR_eq : R = {r0, r1_raw, r2_raw, r3} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ht
        by_cases h0 : t = r0; · exact Or.inl h0
        by_cases h1 : t = r1_raw; · exact Or.inr (Or.inl h1)
        by_cases h2 : t = r2_raw; · exact Or.inr (Or.inr (Or.inl h2))
        have : t ∈ ((R.erase r0).erase r1_raw).erase r2_raw :=
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, ht⟩⟩⟩
        rw [hr3_eq, Finset.mem_singleton] at this; exact Or.inr (Or.inr (Or.inr this))
      · rintro (rfl | rfl | rfl | rfl) <;> assumption
    have hsub3 : I.erase x ⊆ I.filter (G.Adj r3) := fun y hy => by
      have hyI := Finset.mem_of_mem_erase hy
      have hyx := Finset.ne_of_mem_erase hy
      have hsub_y : R.filter (G.Adj y) ⊆ {r0, r3} := fun t ht => by
        have htR := (Finset.mem_filter.mp ht).1
        have hta := (Finset.mem_filter.mp ht).2
        rw [hR_eq] at htR; simp only [Finset.mem_insert, Finset.mem_singleton] at htR
        rcases htR with rfl | rfl | rfl | rfl
        · simp
        · exact absurd (huniq1 y hyI hta.symm) hyx
        · exact absurd (huniq2 y hyI hta.symm) hyx
        · simp
      have hle_y := Finset.card_le_card hsub_y
      have hge_y := hdegI_ge y hyI
      have heq_y := Finset.eq_of_subset_of_card_le hsub_y (by rw [Finset.card_pair h3ne0.symm]; omega)
      exact Finset.mem_filter.mpr ⟨hyI, (Finset.mem_filter.mp (heq_y.symm ▸ (by simp : r3 ∈ ({r0, r3} : Finset V)))).2.symm⟩
    have hr3_3 : (I.filter (G.Adj r3)).card = 3 := by
      have hc := Finset.card_le_card hsub3
      rw [Finset.card_erase_of_mem hxI, hI4] at hc
      have hhi := (hdegR_bd r3 hr3R).2; omega
    have hr3_eq_I : I.filter (G.Adj r3) = I.erase x :=
      (Finset.eq_of_subset_of_card_le hsub3 (by rw [Finset.card_erase_of_mem hxI, hI4, hr3_3])).symm
    have hnr3x : ¬ G.Adj r3 x := fun ha => by
      have : x ∈ I.erase x := hr3_eq_I ▸ Finset.mem_filter.mpr ⟨hxI, ha⟩
      exact Finset.notMem_erase x I this
    have hn13 : ¬ G.Adj r1_raw r3 := fun hadj => by
      have := nbr_card_one_of_adj_deg_one htree hI hmaxI hadj (Finset.mem_sdiff.mp h1R).2
        (Finset.mem_sdiff.mp hr3R).2 hxI h1a hnr3x huniq1
      omega
    have hn23 : ¬ G.Adj r2_raw r3 := fun hadj => by
      have := nbr_card_one_of_adj_deg_one htree hI hmaxI hadj (Finset.mem_sdiff.mp h2R).2
        (Finset.mem_sdiff.mp hr3R).2 hxI h2a hnr3x huniq2
      omega
    -- Now `{x, r1_raw, r2_raw}` is completely disconnected from `r0`!
    have hconn0 := hG.preconnected x r0
    have hno_esc : ∀ {u v : V} (q : G.Walk u v),
        u ∈ ({x, r1_raw, r2_raw} : Finset V) → v ∈ ({x, r1_raw, r2_raw} : Finset V) := by
      intro u v q hu
      induction q with
      | nil => exact hu
      | @cons p q' _ hpq _ ih =>
        apply ih
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl
        · by_cases hqI : q' ∈ I
          · exact absurd hpq (hI hxI hqI (G.ne_of_adj hpq))
          · have hqR : q' ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q', hqI⟩
            rw [hR_eq] at hqR; simp only [Finset.mem_insert, Finset.mem_singleton] at hqR
            rcases hqR with rfl | rfl | rfl | rfl
            · exact absurd hpq.symm hnr0x
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hpq.symm hnr3x
        · by_cases hqI : q' ∈ I
          · exact Or.inl (huniq1 q' hqI hpq)
          · have hqR : q' ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q', hqI⟩
            rw [hR_eq] at hqR; simp only [Finset.mem_insert, Finset.mem_singleton] at hqR
            rcases hqR with rfl | rfl | rfl | rfl
            · exact absurd hpq hn10
            · exact absurd hpq (G.loopless.irrefl _)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hpq hn13
        · by_cases hqI : q' ∈ I
          · exact Or.inl (huniq2 q' hqI hpq)
          · have hqR : q' ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q', hqI⟩
            rw [hR_eq] at hqR; simp only [Finset.mem_insert, Finset.mem_singleton] at hqR
            rcases hqR with rfl | rfl | rfl | rfl
            · exact absurd hpq hn20
            · exact Or.inr (Or.inl rfl)
            · exact absurd hpq (G.loopless.irrefl _)
            · exact absurd hpq hn23
    obtain ⟨p0⟩ := hconn0
    have hr0_in : r0 ∈ ({x, r1_raw, r2_raw} : Finset V) := hno_esc p0 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr0_in
    rcases hr0_in with h | h | h
    · exact hIR x hxI r0 hr0R h.symm
    · exact h1ne0 h.symm
    · exact h2ne0 h.symm
  -- Now we have `r1 ∈ R \ {r0}` with `r1 ~ x` and `|N_I(r1)| ≥ 2`!
  obtain ⟨r1, hr1R, hr1_ne0, hr1x, hr1_ge2⟩ := hex_ge2
  -- By #260 (Universal Degree-3 Dominance Law): **`G.Adj r0 r1`**!
  have hr0r1 : G.Adj r0 r1 :=
    deg3_adj_of_hits_miss_and_deg_ge_two htree hI hI4 hmaxI
      hr0_notI (Finset.mem_sdiff.mp hr1R).2 hxI hnr0x hr1x hr0_3 hr1_ge2
  -- By #258 (`priv_diff_sum_le_two_of_adj`) on `r0 ~ r1`, `|N_I(r1)| = 3` and `r1` misses a unique `a ∈ I.erase x`!
  have hr1_3 : (I.filter (G.Adj r1)).card = 3 := by
    have hsum := priv_diff_sum_le_two_of_adj htree hI hr0r1 hr0_notI (Finset.mem_sdiff.mp hr1R).2
    have h1_priv : 1 ≤ (I.filter (fun z => G.Adj r1 z ∧ ¬ G.Adj r0 z)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxI, hr1x, hnr0x⟩⟩
    have h0_priv : (I.filter (fun z => G.Adj r0 z ∧ ¬ G.Adj r1 z)).card ≤ 1 := by omega
    have hsub : I.filter (G.Adj r0) ⊆
        (I.filter (fun z => G.Adj r0 z ∧ ¬ G.Adj r1 z)) ∪ I.filter (G.Adj r1) := fun z hz => by
      by_cases h1z : G.Adj r1 z
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, h1z⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2, h1z⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hhi := (hdegR_bd r1 hr1R).2
    have h0c : (I.filter (G.Adj r0)).card = 3 := hr0_3
    have hge_r1 : 2 ≤ (I.filter (G.Adj r1)).card := hr1_ge2
    have h1_priv' : 1 ≤ (I.filter (fun z => G.Adj r1 z ∧ ¬ G.Adj r0 z)).card := h1_priv
    have hdisj_r1 : Disjoint (I.filter (fun z => G.Adj r1 z ∧ ¬ G.Adj r0 z))
        (I.filter (G.Adj r0) ∩ I.filter (G.Adj r1)) :=
      Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
    have hun_r1 : (I.filter (fun z => G.Adj r1 z ∧ ¬ G.Adj r0 z)) ∪
        (I.filter (G.Adj r0) ∩ I.filter (G.Adj r1)) ⊆ I.filter (G.Adj r1) := by
      intro z hz; rcases Finset.mem_union.mp hz with h | h
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
      · exact (Finset.mem_inter.mp h).2
    have hsplit0 : (I.filter (G.Adj r0)).card =
        (I.filter (fun z => G.Adj r0 z ∧ ¬ G.Adj r1 z)).card +
        (I.filter (G.Adj r0) ∩ I.filter (G.Adj r1)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
        (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)]
      congr 1; ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
      tauto
    have hle1 := (Finset.card_union_of_disjoint hdisj_r1).symm.trans_le (Finset.card_le_card hun_r1)
    omega
  obtain ⟨a, haI, hnr1a, hall1⟩ := deg3_unique_miss_indep4 hI4 hr1_3
  have hax : a ≠ x := fun he => hnr1a (he ▸ hr1x)
  have hr0a : G.Adj r0 a := hall0 a haI hax
  -- Split the remaining 2 vertices `{b, c} = I \ {x, a}` and `{r2, r3} = R \ {r0, r1}`.
  have hremI_c : ((I.erase x).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hax, haI⟩), Finset.card_erase_of_mem hxI, hI4]
  have hremR_c : ((R.erase r0).erase r1).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr1_ne0, hr1R⟩), Finset.card_erase_of_mem hr0R, show R.card = 4 from hR4]
  obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp hremI_c
  obtain ⟨r2, r3, hr23, hr23_eq⟩ := Finset.card_eq_two.mp hremR_c
  have hb_m : b ∈ (I.erase x).erase a := by rw [hbc_eq]; simp
  have hc_m : c ∈ (I.erase x).erase a := by rw [hbc_eq]; simp
  have hr2_m : r2 ∈ (R.erase r0).erase r1 := by rw [hr23_eq]; simp
  have hr3_m : r3 ∈ (R.erase r0).erase r1 := by rw [hr23_eq]; simp
  have hbI : b ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_m)
  have hcI : c ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_m)
  have hr2R : r2 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr2_m)
  have hr3R : r3 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr3_m)
  have hbx : b ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb_m)
  have hba : b ≠ a := Finset.ne_of_mem_erase hb_m
  have hcx : c ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc_m)
  have hca : c ≠ a := Finset.ne_of_mem_erase hc_m
  have hr2_0 : r2 ≠ r0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr2_m)
  have hr2_1 : r2 ≠ r1 := Finset.ne_of_mem_erase hr2_m
  have hr3_0 : r3 ≠ r0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr3_m)
  have hr3_1 : r3 ≠ r1 := Finset.ne_of_mem_erase hr3_m
  have hr0b : G.Adj r0 b := hall0 b hbI hbx
  have hr0c : G.Adj r0 c := hall0 c hcI hcx
  have hr1b : G.Adj r1 b := hall1 b hbI hba
  have hr1c : G.Adj r1 c := hall1 c hcI hca
  have hR_eq : R = {r0, r1, r2, r3} := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_cases h0 : t = r0; · exact Or.inl h0
      by_cases h1 : t = r1; · exact Or.inr (Or.inl h1)
      have : t ∈ (R.erase r0).erase r1 := Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, ht⟩⟩
      rw [hr23_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hI_eq : I = {x, a, b, c} := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_cases h0 : t = x; · exact Or.inl h0
      by_cases h1 : t = a; · exact Or.inr (Or.inl h1)
      have : t ∈ (I.erase x).erase a := Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, ht⟩⟩
      rw [hbc_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  -- `x` and `a` each have at least one neighbor in `{r2, r3}`!
  have hx_23 : G.Adj r2 x ∨ G.Adj r3 x := by
    by_contra hnot; push Not at hnot
    have hsub : R.filter (G.Adj x) ⊆ {r1} := fun t ht => by
      have htR := (Finset.mem_filter.mp ht).1
      have hta := (Finset.mem_filter.mp ht).2
      rw [hR_eq] at htR; simp only [Finset.mem_insert, Finset.mem_singleton] at htR
      rcases htR with rfl | rfl | rfl | rfl
      · exact absurd hta.symm hnr0x
      · exact Finset.mem_singleton_self _
      · exact absurd hta.symm hnot.1
      · exact absurd hta.symm hnot.2
    have hle := Finset.card_le_card hsub; have hge := hdegI_ge x hxI
    rw [Finset.card_singleton] at hle; omega
  have ha_23 : G.Adj r2 a ∨ G.Adj r3 a := by
    by_contra hnot; push Not at hnot
    have hsub : R.filter (G.Adj a) ⊆ {r0} := fun t ht => by
      have htR := (Finset.mem_filter.mp ht).1
      have hta := (Finset.mem_filter.mp ht).2
      rw [hR_eq] at htR; simp only [Finset.mem_insert, Finset.mem_singleton] at htR
      rcases htR with rfl | rfl | rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd hta.symm hnr1a
      · exact absurd hta.symm hnot.1
      · exact absurd hta.symm hnot.2
    have hle := Finset.card_le_card hsub; have hge := hdegI_ge a haI
    rw [Finset.card_singleton] at hle; omega
  have hnd_xar : ∀ (rx ra : V) (hrxR : rx ∈ R) (hraR : ra ∈ R) (hra_ne : rx ≠ ra)
      (hrx0 : rx ≠ r0) (hrx1 : rx ≠ r1) (hra0 : ra ≠ r0) (hra1 : ra ≠ r1),
      ([x, a, b, c, r0, r1, rx, ra] : List V).Nodup := fun rx ra hrxR hraR hra_ne hrx0 hrx1 hra0 hra1 => by
    simp [hax.symm, hbx.symm, hcx.symm, hIR x hxI r0 hr0R, hIR x hxI r1 hr1R, hIR x hxI rx hrxR, hIR x hxI ra hraR,
          hba.symm, hca.symm, hIR a haI r0 hr0R, hIR a haI r1 hr1R, hIR a haI rx hrxR, hIR a haI ra hraR,
          hbc, hIR b hbI r0 hr0R, hIR b hbI r1 hr1R, hIR b hbI rx hrxR, hIR b hbI ra hraR,
          hIR c hcI r0 hr0R, hIR c hcI r1 hr1R, hIR c hcI rx hrxR, hIR c hcI ra hraR,
          hr1_ne0.symm, hrx0.symm, hra0.symm, hrx1.symm, hra1.symm, hra_ne]
  -- **Main case split:** do `r2` and `r3` both share a single vertex (`x` or `a`), or hit both `x` and `a`?
  have hsolve_hit_both : ∀ (rx ra : V), rx ∈ R → ra ∈ R → rx ≠ ra →
      rx ≠ r0 → rx ≠ r1 → ra ≠ r0 → ra ≠ r1 →
      G.Adj rx x → G.Adj ra a →
      ∃ u v : V, ∃ p : G.Walk u v, p.IsHamiltonian := by
    intro rx ra hrxR hraR hra_ne hrx0 hrx1 hra0 hra1 hrxx hraa
    have hR_perm : R = {r0, r1, rx, ra} := by
      have hrxc : rx = r2 ∨ rx = r3 := by
        rw [hR_eq] at hrxR; simp only [Finset.mem_insert, Finset.mem_singleton] at hrxR
        rcases hrxR with h | h | h | h <;> [exact absurd h hrx0; exact absurd h hrx1; exact Or.inl h; exact Or.inr h]
      have hrac : ra = r2 ∨ ra = r3 := by
        rw [hR_eq] at hraR; simp only [Finset.mem_insert, Finset.mem_singleton] at hraR
        rcases hraR with h | h | h | h <;> [exact absurd h hra0; exact absurd h hra1; exact Or.inl h; exact Or.inr h]
      rw [hR_eq]
      rcases hrxc with h1 | h1 <;> rcases hrac with h2 | h2
      · exact absurd (h1.trans h2.symm) hra_ne
      · rw [h1, h2]
      · rw [h1, h2]; rw [show ({r0, r1, r2, r3} : Finset V) = {r0, r1, r3, r2} by
          congr 1; congr 1; exact Finset.pair_comm r2 r3]
      · exact absurd (h1.trans h2.symm) hra_ne
    have hperm_nodup : ∀ {u0 u1 u2 u3 u4 u5 u6 u7 : V},
        (∀ z, z ∈ [u0, u1, u2, u3, u4, u5, u6, u7] ↔ z ∈ [x, a, b, c, r0, r1, rx, ra]) →
        ([u0, u1, u2, u3, u4, u5, u6, u7] : List V).Nodup := fun hiff =>
      nodup_of_mem_iff_of_length (hnd_xar rx ra hrxR hraR hra_ne hrx0 hrx1 hra0 hra1) rfl hiff
    -- **Subcase 1: `rx ~ ra`!** Explicit Hamiltonian path: `b — r0 — a — ra — rx — x — r1 — c`!
    by_cases hxa : G.Adj rx ra
    · exact ham8 hcardV hr0b.symm hr0a hraa.symm hxa.symm hrxx hr1x.symm hr1c
        (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))
    -- **Subcase 2: `rx` hits `b` or `c` (`G.Adj rx b ∨ G.Adj rx c`)!**
    by_cases hrx_b : G.Adj rx b
    · exact ham8 hcardV hraa hr0a.symm hr0c hr1c.symm hr1x hrxx.symm hrx_b
        (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))
    by_cases hrx_c : G.Adj rx c
    · exact ham8 hcardV hraa hr0a.symm hr0b hr1b.symm hr1x hrxx.symm hrx_c
        (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))
    -- **Subcase 3: `ra` hits `b` or `c` (`G.Adj ra b ∨ G.Adj ra c`)!**
    by_cases hra_b : G.Adj ra b
    · exact ham8 hcardV hrxx hr1x.symm hr1c hr0c.symm hr0a hraa.symm hra_b
        (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))
    by_cases hra_c : G.Adj ra c
    · exact ham8 hcardV hrxx hr1x.symm hr1b hr0b.symm hr0a hraa.symm hra_c
        (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))
    -- **Subcase 4: Neither `rx` nor `ra` hits `{b, c}`!**
    by_cases hrx_a : G.Adj rx a
    · have h2_rx : 2 ≤ (I.filter (G.Adj rx)).card := by
        have hsub : ({x, a} : Finset V) ⊆ I.filter (G.Adj rx) := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hxI, hrxx⟩
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨haI, hrx_a⟩
        rw [← Finset.card_pair hax.symm]; exact Finset.card_le_card hsub
      by_cases hra_x : G.Adj ra x
      · have h2_ra : 2 ≤ (I.filter (G.Adj ra)).card := by
          have hsub : ({x, a} : Finset V) ⊆ I.filter (G.Adj ra) := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨hxI, hra_x⟩
            · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨haI, hraa⟩
          rw [← Finset.card_pair hax.symm]; exact Finset.card_le_card hsub
        have hra_r0 : G.Adj ra r0 :=
          (deg3_adj_of_hits_miss_and_deg_ge_two htree hI hI4 hmaxI hr0_notI
            (Finset.mem_sdiff.mp hraR).2 hxI hnr0x hra_x hr0_3 h2_ra).symm
        exact ham8 hcardV hr1b.symm hr1c hr0c.symm hra_r0.symm hraa hrx_a.symm hrxx
          (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))
      · have huniq_ra : ∀ z ∈ I, G.Adj ra z → z = a := fun z hz hadj => by
          rw [hI_eq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact absurd hadj hra_x
          · rfl
          · exact absurd hadj hra_b
          · exact absurd hadj hra_c
        have hn_ra_r1 : ¬ G.Adj ra r1 := fun hadj => by
          have := nbr_card_one_of_adj_deg_one htree hI hmaxI hadj (Finset.mem_sdiff.mp hraR).2
            (Finset.mem_sdiff.mp hr1R).2 haI hraa hnr1a huniq_ra
          omega
        obtain ⟨S, hSc, hS⟩ := deg_ge_two_of_kappa_ge_two hG hκ2 (by omega) ra
        have hsub : S ⊆ {a, r0} := fun z hz => by
          have ha_z := hS z hz
          by_cases hzI : z ∈ I
          · simp [huniq_ra z hzI ha_z]
          · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzI⟩
            rw [hR_perm] at hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
            rcases hzR with rfl | rfl | rfl | rfl
            · simp
            · exact absurd ha_z hn_ra_r1
            · exact absurd ha_z.symm hxa
            · exact absurd ha_z (G.loopless.irrefl _)
        have hra_r0 : G.Adj ra r0 := by
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (hIR a haI r0 hr0R)]; omega)
          exact hS r0 (heq.symm ▸ by simp)
        exact ham8 hcardV hrxx.symm hrx_a hraa.symm hra_r0 hr0b hr1b.symm hr1c
          (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))
    -- Now `rx ≁ a, b, c`, so `N_I(rx) = {x}`!
    have huniq_rx : ∀ z ∈ I, G.Adj rx z → z = x := fun z hz hadj => by
      rw [hI_eq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hadj hrx_a
      · exact absurd hadj hrx_b
      · exact absurd hadj hrx_c
    have hn_rx_r0 : ¬ G.Adj rx r0 := fun hadj => by
      have := nbr_card_one_of_adj_deg_one htree hI hmaxI hadj (Finset.mem_sdiff.mp hrxR).2
        hr0_notI hxI hrxx hnr0x huniq_rx
      omega
    obtain ⟨S_rx, hSc_rx, hS_rx⟩ := deg_ge_two_of_kappa_ge_two hG hκ2 (by omega) rx
    have hsub_rx : S_rx ⊆ {x, r1} := fun z hz => by
      have hz_a := hS_rx z hz
      by_cases hzI : z ∈ I
      · simp [huniq_rx z hzI hz_a]
      · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzI⟩
        rw [hR_perm] at hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
        rcases hzR with rfl | rfl | rfl | rfl
        · exact absurd hz_a hn_rx_r0
        · simp
        · exact absurd hz_a (G.loopless.irrefl _)
        · exact absurd hz_a hxa
    have hrx_r1 : G.Adj rx r1 := by
      have heq := Finset.eq_of_subset_of_card_le hsub_rx (by rw [Finset.card_pair (hIR x hxI r1 hr1R)]; omega)
      exact hS_rx r1 (heq.symm ▸ by simp)
    by_cases hra_x : G.Adj ra x
    · -- **`b — r0 — c — r1 — rx — x — ra — a`**!
      exact ham8 hcardV hr0b.symm hr0c hr1c.symm hrx_r1.symm hrxx hra_x.symm hraa
        (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))
    · -- `{x, rx}` is separated from `r0` by `{r1}` — contradiction with `κ(G) ≥ 2`!
      exact False.elim (not_cut1_pair hG hκ2 (hIR x hxI r1 hr1R) hr1_ne0.symm
        (fun z hz => by
          by_cases hzI : z ∈ I
          · exact absurd hz (hI hxI hzI (G.ne_of_adj hz))
          · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzI⟩
            rw [hR_perm] at hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
            rcases hzR with rfl | rfl | rfl | rfl
            · exact absurd hz.symm hnr0x
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact absurd hz.symm hra_x)
        (fun z hz => by
          by_cases hzI : z ∈ I
          · exact Or.inl (huniq_rx z hzI hz)
          · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzI⟩
            rw [hR_perm] at hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
            rcases hzR with rfl | rfl | rfl | rfl
            · exact absurd hz hn_rx_r0
            · exact Or.inr rfl
            · exact absurd hz (G.loopless.irrefl _)
            · exact absurd hz hxa)
        (hIR x hxI r0 hr0R).symm hrx0.symm)
  -- Dispatch the 2×2 split `hx_23 × ha_23`:
  rcases hx_23 with hr2x | hr3x <;> rcases ha_23 with hr2a | hr3a
  · -- Both `x` and `a` hit `r2`; check `r3`.
    by_cases hr3x' : G.Adj r3 x
    · exact hsolve_hit_both r3 r2 hr3R hr2R hr23.symm hr3_0 hr3_1 hr2_0 hr2_1 hr3x' hr2a
    by_cases hr3a' : G.Adj r3 a
    · exact hsolve_hit_both r2 r3 hr2R hr3R hr23 hr2_0 hr2_1 hr3_0 hr3_1 hr2x hr3a'
    -- `r3` hits neither `x` nor `a`; since `|N_I(r3)| ≥ 1`, `r3` hits `b` or `c`!
    -- And `r2` hits both `x` and `a`, so `|N_I(r2)| ≥ 2`, forcing **`r2 ~ r0` AND `r2 ~ r1`** by #260!
    have h2_r2 : 2 ≤ (I.filter (G.Adj r2)).card := by
      have hsub : ({x, a} : Finset V) ⊆ I.filter (G.Adj r2) := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_filter.mpr ⟨hxI, hr2x⟩
        · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_filter.mpr ⟨haI, hr2a⟩
      rw [← Finset.card_pair hax.symm]; exact Finset.card_le_card hsub
    have hr2r0 : G.Adj r2 r0 :=
      (deg3_adj_of_hits_miss_and_deg_ge_two htree hI hI4 hmaxI hr0_notI
        (Finset.mem_sdiff.mp hr2R).2 hxI hnr0x hr2x hr0_3 h2_r2).symm
    have hr2r1 : G.Adj r2 r1 :=
      (deg3_adj_of_hits_miss_and_deg_ge_two htree hI hI4 hmaxI (Finset.mem_sdiff.mp hr1R).2
        (Finset.mem_sdiff.mp hr2R).2 haI hnr1a hr2a hr1_3 h2_r2).symm
    obtain ⟨y, hy_m⟩ := Finset.card_pos.mp (by have := (hdegR_bd r3 hr3R).1; omega : 0 < (I.filter (G.Adj r3)).card)
    have hyI := (Finset.mem_filter.mp hy_m).1
    have hr3y := (Finset.mem_filter.mp hy_m).2
    have hbc_hit : G.Adj r3 b ∨ G.Adj r3 c := by
      rw [hI_eq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
      rcases hyI with rfl | rfl | rfl | rfl
      · exact absurd hr3y hr3x'
      · exact absurd hr3y hr3a'
      · exact Or.inl hr3y
      · exact Or.inr hr3y
    have hperm_nodup : ∀ {u0 u1 u2 u3 u4 u5 u6 u7 : V},
        (∀ z, z ∈ [u0, u1, u2, u3, u4, u5, u6, u7] ↔ z ∈ [x, a, b, c, r0, r1, r2, r3]) →
        ([u0, u1, u2, u3, u4, u5, u6, u7] : List V).Nodup := fun hiff =>
      nodup_of_mem_iff_of_length (hnd_xar r2 r3 hr2R hr3R hr23 hr2_0 hr2_1 hr3_0 hr3_1) rfl hiff
    -- **`r3 — b — r0 — a — r2 — x — r1 — c`** (if `r3 ~ b`) or swap `b ↔ c`!
    rcases hbc_hit with hr3b | hr3c
    · exact ham8 hcardV hr3b hr0b.symm hr0a hr2a.symm hr2x hr1x.symm hr1c
        (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))
    · exact ham8 hcardV hr3c hr0c.symm hr0a hr2a.symm hr2x hr1x.symm hr1b
        (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))
  · exact hsolve_hit_both r2 r3 hr2R hr3R hr23 hr2_0 hr2_1 hr3_0 hr3_1 hr2x hr3a
  · exact hsolve_hit_both r3 r2 hr3R hr2R hr23.symm hr3_0 hr3_1 hr2_0 hr2_1 hr3x hr2a
  · -- Both `x` and `a` hit `r3`; symmetric to case 1 (`r2 ↔ r3`).
    by_cases hr2x' : G.Adj r2 x
    · exact hsolve_hit_both r2 r3 hr2R hr3R hr23 hr2_0 hr2_1 hr3_0 hr3_1 hr2x' hr3a
    by_cases hr2a' : G.Adj r2 a
    · exact hsolve_hit_both r3 r2 hr3R hr2R hr23.symm hr3_0 hr3_1 hr2_0 hr2_1 hr3x hr2a'
    obtain ⟨y, hy_m⟩ := Finset.card_pos.mp (by have := (hdegR_bd r2 hr2R).1; omega : 0 < (I.filter (G.Adj r2)).card)
    have hyI := (Finset.mem_filter.mp hy_m).1
    have hr2y := (Finset.mem_filter.mp hy_m).2
    have hbc_hit : G.Adj r2 b ∨ G.Adj r2 c := by
      rw [hI_eq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
      rcases hyI with rfl | rfl | rfl | rfl
      · exact absurd hr2y hr2x'
      · exact absurd hr2y hr2a'
      · exact Or.inl hr2y
      · exact Or.inr hr2y
    have hperm_nodup : ∀ {u0 u1 u2 u3 u4 u5 u6 u7 : V},
        (∀ z, z ∈ [u0, u1, u2, u3, u4, u5, u6, u7] ↔ z ∈ [x, a, b, c, r0, r1, r2, r3]) →
        ([u0, u1, u2, u3, u4, u5, u6, u7] : List V).Nodup := fun hiff =>
      nodup_of_mem_iff_of_length (hnd_xar r2 r3 hr2R hr3R hr23 hr2_0 hr2_1 hr3_0 hr3_1) rfl hiff
    rcases hbc_hit with hr2b | hr2c
    · exact ham8 hcardV hr2b hr0b.symm hr0a hr3a.symm hr3x hr1x.symm hr1c
        (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))
    · exact ham8 hcardV hr2c hr0c.symm hr0a hr3a.symm hr3x hr1x.symm hr1b
        (hperm_nodup (by intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h])))

/-- **Unconditional Closure of ALL `|I| = 4, |R| = 4` (`n = 8, α = 4`) (Module #264):**
Every `2`-connected graph with `TreeLe G 4`, a maximum independent set `I` of size `4`,
and `|V \ I| = 4` has an explicit Hamiltonian path of length `7`! -/
theorem hamPath_of_indep4_compl4_kappa2_tree4 {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI4 : I.card = 4) (hmaxI : I.card = G.indepNum)
    (hR4 : (Finset.univ \ I).card = 4) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_cases hdeg3 : ∃ r0 ∈ Finset.univ \ I, (I.filter (G.Adj r0)).card = 3
  · obtain ⟨r0, hr0R, hr0_3⟩ := hdeg3
    exact hamPath_of_indep4_compl4_has_deg3 hG hκ2 htree hI hI4 hmaxI hR4 hr0R hr0_3
  · push Not at hdeg3
    refine hamPath_of_indep4_compl4_deg_le_two hG hκ2 hI hI4 hR4 (fun r hr => ?_)
    have hhi := (max_indep_compl_nbr_bounds htree hI hmaxI (Finset.mem_sdiff.mp hr).2).2
    have hne := hdeg3 r hr
    omega

/-- **Strongest Quantitative Bound for A.1 (`κ ≥ 2, tree(G) ≤ 4`) (Module #264):**
Every non-traceable `2`-connected graph with `TreeLe G 4` satisfies
`4 ≤ G.indepNum`, `4 ≤ Fintype.card V - G.indepNum`, **`9 ≤ Fintype.card V`**,
and `5 * G.indepNum ≤ 3 * Fintype.card V`. -/
theorem non_traceable_kappa2_tree4_bounds_n9 {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (htree : TreeLe G 4)
    (hnt : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    4 ≤ G.indepNum ∧ 4 ≤ Fintype.card V - G.indepNum ∧
    9 ≤ Fintype.card V ∧ 5 * G.indepNum ≤ 3 * Fintype.card V := by
  classical
  obtain ⟨hα4, hR4, hV8, h53⟩ := non_traceable_kappa2_tree4_bounds_strong hG hκ2 hcard3 htree hnt
  have hV9 : 9 ≤ Fintype.card V := by
    by_contra hlt
    have hVeq : Fintype.card V = 8 := by omega
    obtain ⟨I, hI_indep⟩ := G.exists_isNIndepSet_indepNum
    have hI_set : G.IsIndepSet (I : Set V) := hI_indep.1
    have hI_eq : I.card = G.indepNum := hI_indep.2
    have hI4 : I.card = 4 := by omega
    have hRc4 : (Finset.univ \ I).card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]; omega
    exact hnt (hamPath_of_indep4_compl4_kappa2_tree4 hG hκ2 htree hI_set hI4 hI_eq hRc4)
  exact ⟨hα4, hR4, hV9, h53⟩

end ProofGen.Conjecture199.Kappa2Tree4R4
