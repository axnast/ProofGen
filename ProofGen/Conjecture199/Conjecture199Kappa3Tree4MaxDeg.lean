import ProofGen.Conjecture199.Conjecture199Kappa3Tree4AntiEdge

/-!
# WOWII Conjecture 199 — A.1: Exact `3`-Regularity & Twin/2-Shared Law for `κ ≥ 3, 2α = n` (Module #366)

When a `3`-connected `TreeLe G 4` graph achieves the tight double-counting bound
**`2 · α(G) = |V|`** (from **#357** `kappa_tree4_indep_double_count`), for ANY
maximum independent set `I` (`|I| = α`) and `R = V \ I` (`|R| = α`):

1. **`kappa3_tree4_tight_3reg_I_and_R`**:
   - **Every `x ∈ I` has `deg_R(x) = 3` (EXACTLY `3` neighbors in `R`)!**
   - **Every `r ∈ R` has `deg_I(r) = 3` (EXACTLY `3` neighbors in `I`)!**
2. **`kappa3_tree4_tight_edge_twin_or_shared2`**:
   Consequently, for **EVERY** edge `r1 ~ r2` in `R`:
   - Either **`N_I(r1) = N_I(r2)`** (exact twin pair in `R`),
   - Or **`|N_I(r1) ∩ N_I(r2)| = 2 ∧ |N_I(r1) \ N_I(r2)| = 1 ∧ |N_I(r2) \ N_I(r1)| = 1`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4MaxDeg

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa3Tree4SymDiff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact `3`-regularity between `I` and `R = V \ I` when `2·α = n` (Module #366).** -/
theorem kappa3_tree4_tight_3reg_I_and_R {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hIcard : I.card = G.indepNum)
    (htight : 2 * G.indepNum = Fintype.card V) :
    (∀ x ∈ I, ((Finset.univ \ I).filter (G.Adj x)).card = 3) ∧
    (∀ r ∈ Finset.univ \ I, (I.filter (G.Adj r)).card = 3) := by
  let R : Finset V := Finset.univ \ I
  have hRcard : R.card = I.card := by
    have h : R.card = Fintype.card V - I.card := by
      change (Finset.univ \ I).card = Fintype.card V - I.card
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
    rw [hIcard] at h ⊢
    omega
  have hdeg_ge : ∀ x ∈ I, 3 ≤ (R.filter (G.Adj x)).card := fun x hxI => by
    let N := Finset.univ.filter (G.Adj x)
    have hκ_le : vertexConnectivity G ≤ N.card := by
      unfold vertexConnectivity; rw [ite_eq_left hG]
      by_cases hcard : N.card = Fintype.card V - 1
      · exact Nat.sInf_le ⟨N, rfl, Or.inr hcard⟩
      · have hxN : x ∉ N := fun h => G.loopless.irrefl x (Finset.mem_filter.mp h).2
        have hex : ∃ y : V, y ≠ x ∧ y ∉ N := by
          by_contra hall; push Not at hall
          have hEq : N = Finset.univ.erase x := by
            ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => fun he => hxN (he ▸ h), hall y⟩
          exact hcard (by rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ])
        obtain ⟨y, hyx, hyN⟩ := hex
        have hnc : ¬ (G.induce (N : Set V)ᶜ).Connected := by
          intro hconn
          obtain ⟨p⟩ := hconn.preconnected ⟨x, hxN⟩ ⟨y, hyN⟩
          cases p with
          | nil => exact hyx rfl
          | @cons _ z _ hxz _ =>
            exact z.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩)
        exact Nat.sInf_le ⟨N, rfl, Or.inl hnc⟩
    have hsub : N ⊆ R.filter (G.Adj x) := fun y hy => by
      have hadj := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ?_⟩, hadj⟩
      intro hyI; exact hI hxI hyI (G.ne_of_adj hadj) hadj
    exact (hκ3.trans hκ_le).trans (Finset.card_le_card hsub)
  have hdeg_le : ∀ r ∈ R, (I.filter (G.Adj r)).card ≤ 3 := fun r hrR => by
    have hrI : r ∉ I := (Finset.mem_sdiff.mp hrR).2
    exact indep_nbrs_le_three_of_tree_le_4 htree (fun h => hrI (Finset.mem_filter.mp h).1)
      (fun x hx z hz hxz ha => hI (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1 hxz ha)
      (fun x hx => (Finset.mem_filter.mp hx).2)
  have hsum_eq : ∑ x ∈ I, (R.filter (G.Adj x)).card = ∑ r ∈ R, (I.filter (G.Adj r)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  have hsum_I : ∑ x ∈ I, (R.filter (G.Adj x)).card = ∑ _x ∈ I, 3 := by
    have hlo : 3 * I.card ≤ ∑ x ∈ I, (R.filter (G.Adj x)).card := by
      calc 3 * I.card = ∑ _x ∈ I, 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ I, (R.filter (G.Adj x)).card := Finset.sum_le_sum hdeg_ge
    have hhi : ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ 3 * R.card := by
      calc ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ ∑ _r ∈ R, 3 := Finset.sum_le_sum hdeg_le
        _ = 3 * R.card := by simp [mul_comm]
    simp only [Finset.sum_const, smul_eq_mul]
    omega
  have hsum_R : ∑ r ∈ R, (I.filter (G.Adj r)).card = ∑ _r ∈ R, 3 := by
    rw [← hsum_eq, hsum_I]
    simp only [Finset.sum_const, smul_eq_mul, hRcard]
  refine ⟨fun x hx => ?_, fun r hr => ?_⟩
  · have := (Finset.sum_eq_sum_iff_of_le hdeg_ge).mp hsum_I.symm x hx
    exact this.symm
  · exact (Finset.sum_eq_sum_iff_of_le hdeg_le).mp hsum_R r hr

/-- **Twin-or-2-shared law on every edge `r1 ~ r2` in `R` when `2·α = n` (Module #366).** -/
theorem kappa3_tree4_tight_edge_twin_or_shared2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hIcard : I.card = G.indepNum)
    (htight : 2 * G.indepNum = Fintype.card V)
    {r1 r2 : V} (hr1I : r1 ∉ I) (hr2I : r2 ∉ I) (hr12 : G.Adj r1 r2) :
    I.filter (G.Adj r1) = I.filter (G.Adj r2) ∨
    ((I.filter (G.Adj r1) ∩ I.filter (G.Adj r2)).card = 2 ∧
     (I.filter (G.Adj r1) \ I.filter (G.Adj r2)).card = 1 ∧
     (I.filter (G.Adj r2) \ I.filter (G.Adj r1)).card = 1) := by
  have hr1R : r1 ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r1, hr1I⟩
  have hN1_card : (I.filter (G.Adj r1)).card = 3 :=
    (kappa3_tree4_tight_3reg_I_and_R hG hκ3 htree hI hIcard htight).2 r1 hr1R
  by_cases hsub : I.filter (G.Adj r2) ⊆ I.filter (G.Adj r1)
  · left
    have hr2R : r2 ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r2, hr2I⟩
    have hN2_card : (I.filter (G.Adj r2)).card = 3 :=
      (kappa3_tree4_tight_3reg_I_and_R hG hκ3 htree hI hIcard htight).2 r2 hr2R
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hN1_card, hN2_card])).symm
  · right
    obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.mp hsub
    exact tree4_edge_deg3_shared_eq_two htree hI hr12 hr1I hr2I hN1_card
      (Finset.mem_filter.mp hy2).1 (Finset.mem_filter.mp hy2).2
      (fun h => hy1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy2).1, h⟩))

end ProofGen.Conjecture199.Kappa3Tree4MaxDeg
