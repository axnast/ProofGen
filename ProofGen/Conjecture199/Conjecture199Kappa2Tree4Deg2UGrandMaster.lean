import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UABUniversalFull

/-!
# WOWII Conjecture 199 — A.1: Grand Master Closure of `|C1| = 1, s1 ≁ s2, U ≠ ∅` (Module #342)

Given **ANY** spanning simple path `pU : G.Walk d1 d2` covering `U ∪ D_U` whose
endpoints `d1, d2 ∈ D_U` both hit vertices `y1, y2 ∈ U` (produced by `#338`/`#339`),
this module combines **#340** (`A = ∅`) and **#341** (`A ≠ ∅, B ≠ ∅`) plus the
exact `s1 ↔ s2` symmetry (`B = ∅`) to close **ALL 4 combinations of `(A, B)`**
and **ALL 3 structures of `D_free`** (empty, traceable, 2 cliques) **100% unconditionally**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UGrandMaster

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2UAllCasesClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2UABUniversalFull

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **100% Unconditional closure of `|C1| = 1, s1 ≁ s2, U ≠ ∅, B = ∅`
(exact `s1 ↔ s2` symmetry of `#340`, Module #342)!** -/
theorem hamPath_of_deg2_U_B_empty_full {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 y1 y2 : V}
    (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hs1d1 : G.Adj s1 d1) (hs2d1 : G.Adj s2 d1)
    (hs1d2 : G.Adj s1 d2) (hs2d2 : G.Adj s2 d2)
    (hy1_ne : y1 ≠ v ∧ y1 ≠ s1 ∧ y1 ≠ s2 ∧ ¬ G.Adj s1 y1 ∧ ¬ G.Adj s2 y1)
    (hy2_ne : y2 ≠ v ∧ y2 ≠ s1 ∧ y2 ≠ s2 ∧ ¬ G.Adj s1 y2 ∧ ¬ G.Adj s2 y2)
    (hd1y1 : G.Adj d1 y1) (hd2y2 : G.Adj d2 y2)
    {S_U R : Finset V}
    (hSU_sub : ∀ x ∈ S_U, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2)
    (hR_sub : ∀ x ∈ R, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x ∧
      (¬ G.Adj s2 x ∨ (G.Adj s2 x ∧ ¬ G.Adj x y1 ∧ ¬ G.Adj x y2)))
    (hSR_disj : Disjoint S_U R)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ S_U ∨ x ∈ R)
    (pU : G.Walk d1 d2) (hndU : pU.support.Nodup)
    (hmU : ∀ x ∈ pU.support, x ∈ S_U) (hcU : ∀ x ∈ S_U, x ∈ pU.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian :=
  hamPath_of_deg2_U_A_empty_full htree hs12.symm (fun h => hns12 h.symm)
    hvs2 hvs1 (fun w hw => (hv_nbr w hw).symm)
    ⟨hd1_ne.1, hd1_ne.2.2, hd1_ne.2.1⟩
    ⟨hd2_ne.1, hd2_ne.2.2, hd2_ne.2.1⟩
    hs2d1 hs1d1 hs2d2 hs1d2
    ⟨hy1_ne.1, hy1_ne.2.2.1, hy1_ne.2.1, hy1_ne.2.2.2.2, hy1_ne.2.2.2.1⟩
    ⟨hy2_ne.1, hy2_ne.2.2.1, hy2_ne.2.1, hy2_ne.2.2.2.2, hy2_ne.2.2.2.1⟩
    hd1y1 hd2y2
    (fun x hx => ⟨(hSU_sub x hx).1, (hSU_sub x hx).2.2, (hSU_sub x hx).2.1⟩)
    (fun x hx => by
      have hp := hR_sub x hx
      exact ⟨hp.1, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩)
    hSR_disj
    (fun x => by
      rcases hcover x with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
    pU hndU hmU hcU

/-- **GRAND MASTER closure of `|C1| = 1, s1 ≁ s2, U ≠ ∅` given ANY `U`-chain
`pU : G.Walk d1 d2` covering `U ∪ D_U` (Module #342)!**
Simultaneously handles ALL combinations of `A = ∅ / ≠ ∅`, `B = ∅ / ≠ ∅`, and
arbitrary `D_free`! -/
theorem hamPath_of_deg2_U_GRAND_MASTER {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 y1 y2 : V}
    (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hs1d1 : G.Adj s1 d1) (hs2d1 : G.Adj s2 d1)
    (hs1d2 : G.Adj s1 d2) (hs2d2 : G.Adj s2 d2)
    (hy1_ne : y1 ≠ v ∧ y1 ≠ s1 ∧ y1 ≠ s2 ∧ ¬ G.Adj s1 y1 ∧ ¬ G.Adj s2 y1)
    (hy2_ne : y2 ≠ v ∧ y2 ≠ s1 ∧ y2 ≠ s2 ∧ ¬ G.Adj s1 y2 ∧ ¬ G.Adj s2 y2)
    (hd1y1 : G.Adj d1 y1) (hd2y2 : G.Adj d2 y2)
    {A B S_U Dfree : Finset V}
    (hA_sub : ∀ x ∈ A, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x ∧ ¬ G.Adj s2 x)
    (hB_sub : ∀ x ∈ B, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s2 x ∧ ¬ G.Adj s1 x)
    (hSU_sub : ∀ x ∈ S_U, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2)
    (hF_sub : ∀ x ∈ Dfree, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x ∧ G.Adj s2 x ∧
      ¬ G.Adj x y1 ∧ ¬ G.Adj x y2)
    (hAB_d : Disjoint A B) (hAU_d : Disjoint A S_U) (hAF_d : Disjoint A Dfree)
    (hBU_d : Disjoint B S_U) (hBF_d : Disjoint B Dfree) (hUF_d : Disjoint S_U Dfree)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ A ∨ x ∈ B ∨ x ∈ S_U ∨ x ∈ Dfree)
    (pU : G.Walk d1 d2) (hndU : pU.support.Nodup)
    (hmU : ∀ x ∈ pU.support, x ∈ S_U) (hcU : ∀ x ∈ S_U, x ∈ pU.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    · exact hamPath_of_deg2_U_AB_universal_full htree hs12 hns12 hvs1 hvs2 hv_nbr
        hd1_ne hd2_ne hs1d1 hs2d1 hs1d2 hs2d2 hy1_ne hy2_ne hd1y1 hd2y2
        hAne hBne hA_sub hB_sub hSU_sub
        (fun x hx => by
          have hp := hF_sub x hx
          exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩)
        hAB_d hAU_d hAF_d hBU_d hBF_d hUF_d hcover pU hndU hmU hcU
    · have hBempty : ∀ x : V, x ∉ B := fun x hx => hBne ⟨x, hx⟩
      exact hamPath_of_deg2_U_B_empty_full htree hs12 hns12 hvs1 hvs2 hv_nbr
        hd1_ne hd2_ne hs1d1 hs2d1 hs1d2 hs2d2 hy1_ne hy2_ne hd1y1 hd2y2
        hSU_sub
        (fun x hx => by
          rcases Finset.mem_union.mp hx with hA | hF
          · have hp := hA_sub x hA
            exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, Or.inl hp.2.2.2.2⟩
          · have hp := hF_sub x hF
            exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
              Or.inr ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩⟩)
        (Finset.disjoint_union_right.mpr ⟨hAU_d.symm, hUF_d⟩)
        (fun x => by
          rcases hcover x with rfl | rfl | rfl | hA | hB | hU | hF
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_left Dfree hA))))
          · exact absurd hB (hBempty x)
          · exact Or.inr (Or.inr (Or.inr (Or.inl hU)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_right A hF)))))
        pU hndU hmU hcU
  · have hAempty : ∀ x : V, x ∉ A := fun x hx => hAne ⟨x, hx⟩
    exact hamPath_of_deg2_U_A_empty_full htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd1_ne hd2_ne hs1d1 hs2d1 hs1d2 hs2d2 hy1_ne hy2_ne hd1y1 hd2y2
      hSU_sub
      (fun x hx => by
        rcases Finset.mem_union.mp hx with hB | hF
        · have hp := hB_sub x hB
          exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, Or.inl hp.2.2.2.2⟩
        · have hp := hF_sub x hF
          exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1,
            Or.inr ⟨hp.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩⟩)
      (Finset.disjoint_union_right.mpr ⟨hBU_d.symm, hUF_d⟩)
      (fun x => by
        rcases hcover x with rfl | rfl | rfl | hA | hB | hU | hF
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd hA (hAempty x)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_left Dfree hB))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hU)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_right B hF)))))
      pU hndU hmU hcU

end ProofGen.Conjecture199.Kappa2Tree4Deg2UGrandMaster
