import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UMixedMirror

/-!
# WOWII Conjecture 199 — A.1: Master Closure of `|C1| = 1, s1 ≁ s2, U = K, D = {d1, d2}` (Module #323)

Single-import master theorem closing **ALL** `4` nonempty `(A, B)` combinations
(`A` traceable / 2-cliques × `B` traceable / 2-cliques) AND the empty-`A`/empty-`B`
subcases for `|C1| = 1, s1 ≁ s2, U = K, D = {d1, d2}` under `TreeLe G 4`!

Re-exports and unifies **#317–#322**:
- `hamPath_of_deg2_U_master_all_four` (ALL 4 nonempty cases dispatched in one theorem!)
- `a1_U_two_D_nbrs` (from **#317**)
- `a1_U_no_AB` (from **#319**)
- `a1_U_A_empty_B_traceable` (from **#320**)

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UMaster

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2UClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2UFullClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2UAllFourCases
open ProofGen.Conjecture199.Kappa2Tree4Deg2UMixedClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2UMixedMirror

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev a1_U_two_D_nbrs := @deg2_U_implies_two_D_nbrs
abbrev a1_U_no_AB := @hamPath_of_deg2_U_no_AB
abbrev a1_U_A_empty_B_traceable := @hamPath_of_deg2_U_A_empty_B_traceable

/-- **Master `U = K, D = {d1, d2}` closure (Module #323):**
Dispatches ALL 4 nonempty `(A, B)` cases (`traceable` or `2-clique` decomposition)
to **#319**, **#320**, **#321**, **#322** in a single unconditional theorem! -/
theorem hamPath_of_deg2_U_master_all_four {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 y1 y2 : V}
    (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hs1d1 : G.Adj s1 d1) (hs2d1 : G.Adj s2 d1)
    (hs1d2 : G.Adj s1 d2) (hs2d2 : G.Adj s2 d2)
    {A B K : Finset V}
    (hA_sub : ∀ x ∈ A, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x ∧ ¬ G.Adj s2 x)
    (hB_sub : ∀ x ∈ B, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s2 x ∧ ¬ G.Adj s1 x)
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x ∧ ¬ G.Adj s2 x)
    (hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hAB_disj : Disjoint A B) (hAK_disj : Disjoint A K) (hBK_disj : Disjoint B K)
    (hd1_not : d1 ∉ A ∧ d1 ∉ B ∧ d1 ∉ K) (hd2_not : d2 ∉ A ∧ d2 ∉ B ∧ d2 ∉ K)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x = d1 ∨ x = d2 ∨ x ∈ A ∨ x ∈ B ∨ x ∈ K)
    (hy1 : y1 ∈ K) (hd1y1 : G.Adj d1 y1)
    (hy2 : y2 ∈ K) (hd2y2 : G.Adj d2 y2)
    (pM : G.Walk d1 d2) (hnM : pM.support.Nodup)
    (hM_sub : ∀ x ∈ pM.support, x = d1 ∨ x = d2 ∨ x ∈ K) (hM_cov : ∀ x ∈ K, x ∈ pM.support)
    (hA_dec : (∃ a1 a2 : V, ∃ pA : G.Walk a1 a2,
        pA.support.Nodup ∧ (∀ x ∈ pA.support, x ∈ A) ∧ (∀ x ∈ A, x ∈ pA.support)) ∨
      (∃ (A1 A2 : Finset V) (a11 a12 a21 a22 : V) (pA1 : G.Walk a11 a12) (pA2 : G.Walk a21 a22),
        Disjoint A1 A2 ∧ A1 ∪ A2 = A ∧ pA1.support.Nodup ∧ pA2.support.Nodup ∧
        (∀ x ∈ pA1.support, x ∈ A1) ∧ (∀ x ∈ A1, x ∈ pA1.support) ∧
        (∀ x ∈ pA2.support, x ∈ A2) ∧ (∀ x ∈ A2, x ∈ pA2.support)))
    (hB_dec : (∃ b1 b2 : V, ∃ pB : G.Walk b1 b2,
        pB.support.Nodup ∧ (∀ x ∈ pB.support, x ∈ B) ∧ (∀ x ∈ B, x ∈ pB.support)) ∨
      (∃ (B1 B2 : Finset V) (b11 b12 b21 b22 : V) (pB1 : G.Walk b11 b12) (pB2 : G.Walk b21 b22),
        Disjoint B1 B2 ∧ B1 ∪ B2 = B ∧ pB1.support.Nodup ∧ pB2.support.Nodup ∧
        (∀ x ∈ pB1.support, x ∈ B1) ∧ (∀ x ∈ B1, x ∈ pB1.support) ∧
        (∀ x ∈ pB2.support, x ∈ B2) ∧ (∀ x ∈ B2, x ∈ pB2.support))) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  rcases hA_dec with ⟨a1, a2, pA, hnA, hmA, hcA⟩ |
      ⟨A1, A2, a11, a12, a21, a22, pA1, pA2, hA12, hAun, hnA1, hnA2, hmA1, hcA1, hmA2, hcA2⟩ <;>
  rcases hB_dec with ⟨b1, b2, pB, hnB, hmB, hcB⟩ |
      ⟨B1, B2, b11, b12, b21, b22, pB1, pB2, hB12, hBun, hnB1, hnB2, hmB1, hcB1, hmB2, hcB2⟩
  · exact hamPath_of_deg2_U_AB_traceable htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd1_ne hd2_ne hs1d1 hs2d1 hs1d2 hs2d2 hA_sub hB_sub hK_sub
      hAB_disj hAK_disj hBK_disj hd1_not hd2_not hcover
      hy1 hd1y1 hy2 hd2y2 pA pM pB hnA hnM hnB hmA hcA hmB hcB hM_sub hM_cov
  · exact hamPath_of_deg2_U_A_traceable_B_two_cliques htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd1_ne hd2_ne hs1d1 hs2d1 hs1d2 hs2d2 hA_sub (hBun ▸ hB_sub) hK_sub
      hB12 (hBun ▸ hAB_adj) hAK_disj (hBun ▸ hBK_disj) (hBun ▸ hAB_disj)
      ⟨hd1_not.1, hBun ▸ hd1_not.2.1, hd1_not.2.2⟩
      ⟨hd2_not.1, hBun ▸ hd2_not.2.1, hd2_not.2.2⟩
      (fun x => by
        rcases hcover x with h | h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · rw [← hBun] at h
          rcases Finset.mem_union.mp h with h1 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
      hy1 hd1y1 hy2 hd2y2 pA pB1 pM pB2 hnA hnB1 hnM hnB2 hmA hcA hmB1 hcB1 hmB2 hcB2 hM_sub hM_cov
  · exact hamPath_of_deg2_U_A_two_cliques_B_traceable htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd1_ne hd2_ne hs1d1 hs2d1 hs1d2 hs2d2 (hAun ▸ hA_sub) hB_sub hK_sub
      hA12 (hAun ▸ hAB_adj) (hAun ▸ hAK_disj) hBK_disj (hAun ▸ hAB_disj)
      ⟨hAun ▸ hd1_not.1, hd1_not.2.1, hd1_not.2.2⟩
      ⟨hAun ▸ hd2_not.1, hd2_not.2.1, hd2_not.2.2⟩
      (fun x => by
        rcases hcover x with h | h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · rw [← hAun] at h
          rcases Finset.mem_union.mp h with h1 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
      hy1 hd1y1 hy2 hd2y2 pA1 pA2 pM pB hnA1 hnA2 hnM hnB hmA1 hcA1 hmA2 hcA2 hmB hcB hM_sub hM_cov
  · exact hamPath_of_deg2_U_two_cliques_AB htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd1_ne hd2_ne hs1d1 hs2d1 hs1d2 hs2d2 (hAun ▸ hA_sub) (hBun ▸ hB_sub) hK_sub
      hA12 hB12 (hAun ▸ hBun ▸ hAB_adj) (hAun ▸ hAK_disj) (hBun ▸ hBK_disj) (hAun ▸ hBun ▸ hAB_disj)
      ⟨hAun ▸ hd1_not.1, hBun ▸ hd1_not.2.1, hd1_not.2.2⟩
      ⟨hAun ▸ hd2_not.1, hBun ▸ hd2_not.2.1, hd2_not.2.2⟩
      (fun x => by
        rcases hcover x with h | h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · rw [← hAun] at h
          rcases Finset.mem_union.mp h with h1 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))
        · rw [← hBun] at h
          rcases Finset.mem_union.mp h with h1 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
      hy1 hd1y1 hy2 hd2y2 pA1 pA2 pB1 pB2 pM hnA1 hnA2 hnB1 hnB2 hnM
      hmA1 hcA1 hmA2 hcA2 hmB1 hcB1 hmB2 hcB2 hM_sub hM_cov

end ProofGen.Conjecture199.Kappa2Tree4Deg2UMaster
