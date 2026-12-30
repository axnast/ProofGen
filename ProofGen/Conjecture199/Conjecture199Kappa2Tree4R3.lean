import ProofGen.Conjecture199.Conjecture199Kappa2Tree4SmallR

/-!
# WOWII Conjecture 199 — A.1: Unconditional Closure of `|V \ I| = 3` (`κ ≥ 2, tree(G) ≤ 4`) (Module #257)

**Completely and unconditionally closes `|R| = |V \ I| = 3`** for any
`2`-connected graph `G` with `TreeLe G 4` (zero `sorry`, zero custom axioms):

1. **`hamPath_of_indep4_compl3_kappa2_tree4`**:
   If `I` is independent with `I.card = 4`, `R = univ \ I` has `R.card = 3`,
   `G` is `2`-connected, and `TreeLe G 4`, then `G` has the explicit
   Hamiltonian path **`z — r0 — y — r2 — x — r1 — w`** (all 7 vertices)!
   - By #253 (`K₁,₄`-freeness), each `r ∈ R` misses at least 1 vertex of `I`.
   - Since `2 * 4 = 8 ≤ ∑_{r ∈ R} |N_I(r)| ≤ 3 * 3 = 9`, at least two vertices
     `r0, r1 ∈ R` miss **exactly** 1 vertex of `I` (`x` and `y` respectively).
   - Since `deg_R(x) ≥ 2` and `deg_R(y) ≥ 2`, `x ≠ y`, `x ~ r1, x ~ r2`,
     `y ~ r0, y ~ r2`, and the remaining two vertices `z, w ∈ I` satisfy
     `z ~ r0` and `w ~ r1`!
2. **`non_traceable_kappa2_tree4_bounds_strong`**:
   Every non-traceable `2`-connected graph `G` (`|V| ≥ 3`) with `TreeLe G 4`
   satisfies **`4 ≤ G.indepNum`**, **`4 ≤ Fintype.card V - G.indepNum`**,
   **`8 ≤ Fintype.card V`**, and **`5 * G.indepNum ≤ 3 * Fintype.card V`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4R3

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4SmallR
open ProofGen.Conjecture199.BJLemmaVConeKappa2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Explicit Hamiltonian path `z — r0 — y — r2 — x — r1 — w` when `|I| = 4, |V \ I| = 3` (Module #257).** -/
theorem hamPath_of_indep4_compl3_kappa2_tree4 {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI4 : I.card = 4)
    (hR3 : (Finset.univ \ I).card = 3) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let R : Finset V := Finset.univ \ I
  have hcardV : Fintype.card V = 7 := by
    have hdisj : Disjoint I R := Finset.disjoint_sdiff
    have hunion : I ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hI4] at h
    have hRc : R.card = 3 := hR3
    omega
  have hcard3 : 3 ≤ Fintype.card V := by omega
  -- Every vertex in `I` has ≥ 2 neighbors in `R`.
  have hdegI : ∀ v ∈ I, 2 ≤ (R.filter (G.Adj v)).card := fun v hv => by
    obtain ⟨S, hScard, hS⟩ := deg_ge_two_of_kappa_ge_two hG hκ2 hcard3 v
    have hsub : S ⊆ R.filter (G.Adj v) := fun u hu => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, ?_⟩, hS u hu⟩
      intro huI; exact hI hv huI (G.ne_of_adj (hS u hu)) (hS u hu)
    exact hScard.trans (Finset.card_le_card hsub)
  -- Every vertex in `R` has ≤ 3 neighbors in `I`.
  have hdegR : ∀ r ∈ R, (I.filter (G.Adj r)).card ≤ 3 := fun r hr => by
    have hr_notI : r ∉ I := (Finset.mem_sdiff.mp hr).2
    have hsub_indep : G.IsIndepSet ((I.filter (G.Adj r) : Finset V) : Set V) :=
      hI.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
    have hr_not : r ∉ I.filter (G.Adj r) := fun hm => hr_notI (Finset.mem_filter.mp hm).1
    exact indep_nbrs_le_three_of_tree_le_4 htree hr_not hsub_indep
      (fun a ha => (Finset.mem_filter.mp ha).2)
  -- Double count: `∑_{r ∈ R} |N_I(r)| ≥ 8`, so at least 2 vertices in `R` have `|N_I(r)| = 3`.
  have hsum_lo : 8 ≤ ∑ r ∈ R, (I.filter (G.Adj r)).card := by
    have h1 : 8 ≤ ∑ v ∈ I, (R.filter (G.Adj v)).card := by
      calc 8 = ∑ _ ∈ I, 2 := by simp [hI4]
        _ ≤ ∑ v ∈ I, (R.filter (G.Adj v)).card := Finset.sum_le_sum hdegI
    have hswap : ∑ v ∈ I, (R.filter (G.Adj v)).card = ∑ r ∈ R, (I.filter (G.Adj r)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro v _
      by_cases h : G.Adj v r
      · simp [h, h.symm]
      · simp [h, show ¬ G.Adj r v from fun hr => h hr.symm]
    omega
  -- Extract `r0 ≠ r1 ∈ R` with `|N_I(r0)| = 3` and `|N_I(r1)| = 3`, and remaining `r2 ∈ R`.
  obtain ⟨r0, hr0, hr0_3⟩ : ∃ r0 ∈ R, (I.filter (G.Adj r0)).card = 3 := by
    by_contra hall; push Not at hall
    have hle : ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ ∑ _ ∈ R, 2 :=
      Finset.sum_le_sum fun r hr => by have := hdegR r hr; have := hall r hr; omega
    have hsumR : ∑ _ ∈ R, (2 : ℕ) = 6 := by simp [show R.card = 3 from hR3]
    omega
  obtain ⟨r1, hr1, hr1_ne, hr1_3⟩ : ∃ r1 ∈ R, r1 ≠ r0 ∧ (I.filter (G.Adj r1)).card = 3 := by
    by_contra hall; push Not at hall
    have hsum_er : ∑ r ∈ R.erase r0, (I.filter (G.Adj r)).card ≤ ∑ _ ∈ R.erase r0, 2 :=
      Finset.sum_le_sum fun r hr => by
        have hrR := Finset.mem_of_mem_erase hr
        have hne := Finset.ne_of_mem_erase hr
        have := hdegR r hrR; have := hall r hrR hne; omega
    have hsplit : ∑ r ∈ R, (I.filter (G.Adj r)).card =
        (I.filter (G.Adj r0)).card + ∑ r ∈ R.erase r0, (I.filter (G.Adj r)).card :=
      (Finset.add_sum_erase R _ hr0).symm
    have hcer : (R.erase r0).card = 2 := by
      rw [Finset.card_erase_of_mem hr0, show R.card = 3 from hR3]
    have hsum2 : ∑ _ ∈ R.erase r0, (2 : ℕ) = 4 := by simp [hcer]
    omega
  have hcer2 : ((R.erase r0).erase r1).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr1_ne, hr1⟩),
        Finset.card_erase_of_mem hr0, show R.card = 3 from hR3]
  obtain ⟨r2, hr2_eq⟩ := Finset.card_eq_one.mp hcer2
  have hr2_mem : r2 ∈ (R.erase r0).erase r1 := by rw [hr2_eq]; exact Finset.mem_singleton_self r2
  have hr2 : r2 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr2_mem)
  have hr2_ne1 : r2 ≠ r1 := Finset.ne_of_mem_erase hr2_mem
  have hr2_ne0 : r2 ≠ r0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr2_mem)
  have hR_eq : R = {r0, r1, r2} := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_cases h0 : t = r0; · exact Or.inl h0
      by_cases h1 : t = r1; · exact Or.inr (Or.inl h1)
      have : t ∈ (R.erase r0).erase r1 :=
        Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, ht⟩⟩
      rw [hr2_eq, Finset.mem_singleton] at this; exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl) <;> assumption
  -- Find the unique vertex `x ∈ I` missed by `r0`, and `y ∈ I` missed by `r1`.
  have hmiss0 : (I \ I.filter (G.Adj r0)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hI4, hr0_3]
  have hmiss1 : (I \ I.filter (G.Adj r1)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hI4, hr1_3]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hmiss0
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hmiss1
  have hx_mem : x ∈ I \ I.filter (G.Adj r0) := by rw [hx_eq]; exact Finset.mem_singleton_self x
  have hy_mem : y ∈ I \ I.filter (G.Adj r1) := by rw [hy_eq]; exact Finset.mem_singleton_self y
  have hxI : x ∈ I := (Finset.mem_sdiff.mp hx_mem).1
  have hyI : y ∈ I := (Finset.mem_sdiff.mp hy_mem).1
  have hnx0 : ¬ G.Adj r0 x := fun ha =>
    (Finset.mem_sdiff.mp hx_mem).2 (Finset.mem_filter.mpr ⟨hxI, ha⟩)
  have hny1 : ¬ G.Adj r1 y := fun ha =>
    (Finset.mem_sdiff.mp hy_mem).2 (Finset.mem_filter.mpr ⟨hyI, ha⟩)
  have hall0 : ∀ t ∈ I, t ≠ x → G.Adj r0 t := fun t ht hne => by
    by_contra hna
    have : t ∈ I \ I.filter (G.Adj r0) :=
      Finset.mem_sdiff.mpr ⟨ht, fun hf => hna (Finset.mem_filter.mp hf).2⟩
    rw [hx_eq, Finset.mem_singleton] at this; exact hne this
  have hall1 : ∀ t ∈ I, t ≠ y → G.Adj r1 t := fun t ht hne => by
    by_contra hna
    have : t ∈ I \ I.filter (G.Adj r1) :=
      Finset.mem_sdiff.mpr ⟨ht, fun hf => hna (Finset.mem_filter.mp hf).2⟩
    rw [hy_eq, Finset.mem_singleton] at this; exact hne this
  -- `deg_R(x) ≥ 2` and `deg_R(y) ≥ 2` force `x ≠ y`, `x ~ r1`, `x ~ r2`, `y ~ r0`, `y ~ r2`!
  have hxy : x ≠ y := by
    intro he; subst he
    have hsub : R.filter (G.Adj x) ⊆ {r2} := fun t ht => by
      have htR := (Finset.mem_filter.mp ht).1
      have hta := (Finset.mem_filter.mp ht).2
      rw [hR_eq] at htR; simp only [Finset.mem_insert, Finset.mem_singleton] at htR
      rcases htR with rfl | rfl | rfl
      · exact absurd hta.symm hnx0
      · exact absurd hta.symm hny1
      · exact Finset.mem_singleton_self _
    have hle := Finset.card_le_card hsub
    have hge := hdegI x hxI
    rw [Finset.card_singleton] at hle; omega
  have hr1x : G.Adj r1 x := hall1 x hxI hxy
  have hr0y : G.Adj r0 y := hall0 y hyI hxy.symm
  have hr2x : G.Adj r2 x := by
    by_contra hna
    have hsub : R.filter (G.Adj x) ⊆ {r1} := fun t ht => by
      have htR := (Finset.mem_filter.mp ht).1
      have hta := (Finset.mem_filter.mp ht).2
      rw [hR_eq] at htR; simp only [Finset.mem_insert, Finset.mem_singleton] at htR
      rcases htR with rfl | rfl | rfl
      · exact absurd hta.symm hnx0
      · exact Finset.mem_singleton_self _
      · exact absurd hta.symm hna
    have hle := Finset.card_le_card hsub
    have hge := hdegI x hxI
    rw [Finset.card_singleton] at hle; omega
  have hr2y : G.Adj r2 y := by
    by_contra hna
    have hsub : R.filter (G.Adj y) ⊆ {r0} := fun t ht => by
      have htR := (Finset.mem_filter.mp ht).1
      have hta := (Finset.mem_filter.mp ht).2
      rw [hR_eq] at htR; simp only [Finset.mem_insert, Finset.mem_singleton] at htR
      rcases htR with rfl | rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd hta.symm hny1
      · exact absurd hta.symm hna
    have hle := Finset.card_le_card hsub
    have hge := hdegI y hyI
    rw [Finset.card_singleton] at hle; omega
  -- Extract the remaining 2 vertices `z, w ∈ I \ {x, y}`!
  have hrem_card : ((I.erase x).erase y).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyI⟩),
        Finset.card_erase_of_mem hxI, hI4]
  obtain ⟨z, w, hzw, hzw_eq⟩ := Finset.card_eq_two.mp hrem_card
  have hz_mem : z ∈ (I.erase x).erase y := by rw [hzw_eq]; simp
  have hw_mem : w ∈ (I.erase x).erase y := by rw [hzw_eq]; simp
  have hzI : z ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_mem)
  have hwI : w ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
  have hzx : z ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz_mem)
  have hzy : z ≠ y := Finset.ne_of_mem_erase hz_mem
  have hwx : w ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
  have hwy : w ≠ y := Finset.ne_of_mem_erase hw_mem
  have hr0z : G.Adj r0 z := hall0 z hzI hzx
  have hr1w : G.Adj r1 w := hall1 w hwI hwy
  -- Explicit Hamiltonian path: `z — r0 — y — r2 — x — r1 — w`!
  let p : G.Walk z w :=
    Walk.cons hr0z.symm (Walk.cons hr0y (Walk.cons hr2y.symm
      (Walk.cons hr2x (Walk.cons hr1x.symm (Walk.cons hr1w Walk.nil)))))
  refine ⟨z, w, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨?_, by simp [p, hcardV]⟩
  rw [Walk.isPath_def]
  change ([z, r0, y, r2, x, r1, w] : List V).Nodup
  have hIR : ∀ a ∈ I, ∀ b ∈ R, a ≠ b := fun a ha b hb h =>
    (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
  simp [hIR z hzI r0 hr0, hzy, hIR z hzI r2 hr2, hzx, hIR z hzI r1 hr1, hzw,
        (hIR y hyI r0 hr0).symm, hIR y hyI r2 hr2, hIR y hyI r1 hr1,
        hr1_ne.symm, hr2_ne0.symm, (hIR x hxI r0 hr0).symm, hIR x hxI r1 hr1,
        (hIR w hwI r0 hr0).symm, hxy.symm, hwy.symm,
        (hIR x hxI r2 hr2).symm, hr2_ne1, (hIR w hwI r2 hr2).symm,
        hwx.symm, (hIR w hwI r1 hr1).symm]

/-- **Strengthened master quantitative reduction for A.1 (`κ ≥ 2, tree(G) ≤ 4`) (Module #257):**
Every non-traceable `2`-connected graph with `TreeLe G 4` satisfies
**`4 ≤ G.indepNum`**, **`4 ≤ Fintype.card V - G.indepNum`**, **`8 ≤ Fintype.card V`**,
and **`5 * G.indepNum ≤ 3 * Fintype.card V`**. -/
theorem non_traceable_kappa2_tree4_bounds_strong {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (htree : TreeLe G 4)
    (hnt : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    4 ≤ G.indepNum ∧ 4 ≤ Fintype.card V - G.indepNum ∧
    8 ≤ Fintype.card V ∧ 5 * G.indepNum ≤ 3 * Fintype.card V := by
  classical
  obtain ⟨hα4, hV7, h53⟩ := non_traceable_kappa2_tree4_bounds hG hκ2 hcard3 htree hnt
  have hR4 : 4 ≤ Fintype.card V - G.indepNum := by
    by_contra hlt
    have hR3 : Fintype.card V - G.indepNum = 3 := by omega
    obtain ⟨I, hI_indep⟩ := G.exists_isNIndepSet_indepNum
    have hI_set : G.IsIndepSet (I : Set V) := hI_indep.1
    have hI_eq : I.card = G.indepNum := hI_indep.2
    have hcompl : (Finset.univ \ I).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]; omega
    have hI_le4 : I.card ≤ 4 :=
      indep_le_four_of_compl_eq_three_tree_le_4 hG hκ2 hcard3 htree hI_set hcompl
    exact hnt (hamPath_of_indep4_compl3_kappa2_tree4 hG hκ2 htree hI_set (by omega) hcompl)
  exact ⟨hα4, hR4, by omega, h53⟩

end ProofGen.Conjecture199.Kappa2Tree4R3
