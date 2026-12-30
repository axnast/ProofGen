import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2DUUniversal

/-!
# WOWII Conjecture 199 — A.1: Multiple `U`-Components Structure Theorem (Module #337)

**2-line nuclear double-star theorem** for multiple components `K1, K2` of `U`
(`|C1| = 1, s1 ≁ s2`) under `TreeLe G 4`:

1. **`deg2_U_no_D_hits_two_comps`**:
   **NO `d ∈ D` can hit two distinct `U`-components `K1, K2`!**
   (Proof: on edge `s1 ~ d`, `A1 = {v}` and `A2 = {y1, y2}` form a forbidden
   double-star `|A1| + |A2| = 1 + 2 = 3 > 2`!)
2. **`deg2_U_two_comps_D_complete`**:
   Consequently, for ANY `d1 ∈ D` hitting `y1 ∈ K1` and ANY `d2 ∈ D` hitting
   `y2 ∈ K2` (distinct components of `U`):
   - **`d1 ≠ d2`**, AND
   - **`G.Adj d1 d2`** (BY **#318**: `d1` hits `y1`, and `d2` CANNOT hit `y1` by (1)!)!
   **SO `N_D(K1)` AND `N_D(K2)` ARE *100% DISJOINT* AND *COMPLETELY JOINED* TO EACH OTHER!!**

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UMultiComp

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4Deg2DUUniversal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **NO `d ∈ D` can hit two non-adjacent vertices `y1, y2 ∈ U` (Module #337)!** -/
theorem deg2_U_no_D_hits_two_nonadj {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d y1 y2 : V}
    (hvs1 : G.Adj s1 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd_ne : d ≠ v ∧ d ≠ s1 ∧ d ≠ s2)
    (hy1_ne : y1 ≠ v ∧ y1 ≠ s1 ∧ y1 ≠ s2)
    (hy2_ne : y2 ≠ v ∧ y2 ≠ s1 ∧ y2 ≠ s2)
    (hy12 : y1 ≠ y2) (hn12 : ¬ G.Adj y1 y2)
    (hs1d : G.Adj s1 d) (hn1y1 : ¬ G.Adj s1 y1) (hn1y2 : ¬ G.Adj s1 y2)
    (hdy1 : G.Adj d y1) (hdy2 : G.Adj d y2) :
    False := by
  have hndv : ¬ G.Adj d v := fun h => by
    rcases hv_nbr d h.symm with h1 | h2 <;> [exact hd_ne.2.1 h1; exact hd_ne.2.2 h2]
  have hny1v : ¬ G.Adj y1 v := fun h => by
    rcases hv_nbr y1 h.symm with h1 | h2 <;> [exact hy1_ne.2.1 h1; exact hy1_ne.2.2 h2]
  have hny2v : ¬ G.Adj y2 v := fun h => by
    rcases hv_nbr y2 h.symm with h1 | h2 <;> [exact hy2_ne.2.1 h1; exact hy2_ne.2.2 h2]
  let A1 : Finset V := {v}
  let A2 : Finset V := {y1, y2}
  have hdisjA : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [A1, A2, Finset.mem_singleton, Finset.mem_insert] at hx1 hx2
    subst hx1
    rcases hx2 with h | h <;> [exact hy1_ne.1 h.symm; exact hy2_ne.1 h.symm]
  have hs1_not : s1 ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨G.ne_of_adj hvs1, hy1_ne.2.1.symm, hy2_ne.2.1.symm⟩
  have hd_not : d ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hd_ne.1, G.ne_of_adj hdy1, G.ne_of_adj hdy2⟩
  have hI_indep : G.IsIndepSet ((A1 ∪ A2 : Finset V) : Set V) := by
    intro x hx z hz hxz hadj
    simp only [Finset.mem_coe, A1, A2, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx hz
    rcases hx with rfl | (rfl | rfl) <;> rcases hz with rfl | (rfl | rfl)
    · exact hxz rfl
    · exact hny1v hadj.symm
    · exact hny2v hadj.symm
    · exact hny1v hadj
    · exact hxz rfl
    · exact hn12 hadj
    · exact hny2v hadj
    · exact hn12 hadj.symm
    · exact hxz rfl
  have hle := double_star_priv_le_two_of_tree_le_4 htree hs1d hdisjA
    hs1_not hd_not hI_indep
    (fun x hx => by simp only [A1, Finset.mem_singleton] at hx; subst hx; exact hvs1)
    (fun x hx => by simp only [A1, Finset.mem_singleton] at hx; subst hx; exact hndv)
    (fun x hx => by
      simp only [A2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hdy1; exact hdy2])
    (fun x hx => by
      simp only [A2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hn1y1; exact hn1y2])
  have hc1 : A1.card = 1 := Finset.card_singleton v
  have hc2 : A2.card = 2 := Finset.card_pair hy12
  omega

/-- **`N_D(K1)` and `N_D(K2)` are DISJOINT and COMPLETELY JOINED (Module #337)!** -/
theorem deg2_U_two_comps_D_disj_and_adj {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 y1 y2 : V}
    (hvs1 : G.Adj s1 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hy1_ne : y1 ≠ v ∧ y1 ≠ s1 ∧ y1 ≠ s2)
    (hy2_ne : y2 ≠ v ∧ y2 ≠ s1 ∧ y2 ≠ s2)
    (hy12 : y1 ≠ y2) (hn12 : ¬ G.Adj y1 y2)
    (hs1d1 : G.Adj s1 d1) (hs1d2 : G.Adj s1 d2)
    (hn1y1 : ¬ G.Adj s1 y1) (hn1y2 : ¬ G.Adj s1 y2)
    (hd1y1 : G.Adj d1 y1) (hd2y2 : G.Adj d2 y2) :
    d1 ≠ d2 ∧ G.Adj d1 d2 := by
  have hd12 : d1 ≠ d2 := fun he =>
    deg2_U_no_D_hits_two_nonadj htree hvs1 hv_nbr hd1_ne hy1_ne hy2_ne
      hy12 hn12 hs1d1 hn1y1 hn1y2 hd1y1 (he ▸ hd2y2)
  have hnd2y1 : ¬ G.Adj d2 y1 := fun h =>
    deg2_U_no_D_hits_two_nonadj htree hvs1 hv_nbr hd2_ne hy1_ne hy2_ne
      hy12 hn12 hs1d2 hn1y1 hn1y2 h hd2y2
  have hadj := (deg2_D_hitting_U_adj_or_both_hit htree hd12 hvs1 hv_nbr
    hd1_ne hd2_ne hy1_ne hs1d1 hs1d2 hn1y1 hd1y1).resolve_right hnd2y1
  exact ⟨hd12, hadj⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2UMultiComp
