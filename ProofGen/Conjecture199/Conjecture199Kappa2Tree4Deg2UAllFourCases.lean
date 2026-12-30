import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UFullClose

/-!
# WOWII Conjecture 199 — A.1: Closing `A = A1 ⊔ A2, B = B1 ⊔ B2` With `U = K, D = {d1, d2}` (Module #320)

Completes the **remaining `U = K, D = {d1, d2}` Hamiltonian path cases** using
**#317** (`d1 — pK — d2`) and **#318** (`d1, d2` universal to ALL of `A ∪ B`!):

1. **`hamPath_of_deg2_U_A_empty_B_traceable`**:
   **`v — s1 — d1 — pK — d2 — pB — s2`**.
2. **`hamPath_of_deg2_U_A_traceable_B_empty`**:
   **`v — s1 — pA — d1 — pK — d2 — s2`**.
3. **`hamPath_of_deg2_U_two_cliques_AB`**:
   **`A1 — s1 — v — s2 — B1 — A2 — d1 — pK — d2 — B2`** —
   requires **ZERO edges** between `A1, A2` and **ZERO edges** between `B1, B2`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UAllFourCases

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2DUUniversal

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Unconditional `v — s1 — d1 — pK — d2 — pB — s2` (Module #320).** -/
theorem hamPath_of_deg2_U_A_empty_B_traceable {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 y2 b1 b2 : V}
    (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hs1d1 : G.Adj s1 d1) (hs1d2 : G.Adj s1 d2) (hs2d2 : G.Adj s2 d2)
    {B K : Finset V}
    (hB_sub : ∀ x ∈ B, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s2 x ∧ ¬ G.Adj s1 x)
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x ∧ ¬ G.Adj s2 x)
    (hBK_disj : Disjoint B K)
    (hd1_not : d1 ∉ B ∧ d1 ∉ K) (hd2_not : d2 ∉ B ∧ d2 ∉ K)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x = d1 ∨ x = d2 ∨ x ∈ B ∨ x ∈ K)
    (hy2 : y2 ∈ K) (hd2y2 : G.Adj d2 y2)
    (pM : G.Walk d1 d2) (pB : G.Walk b1 b2)
    (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support)
    (hM_sub : ∀ x ∈ pM.support, x = d1 ∨ x = d2 ∨ x ∈ K) (hM_cov : ∀ x ∈ K, x ∈ pM.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  have hb1_p := hB_sub b1 (hmB b1 pB.start_mem_support)
  have hy2_p := hK_sub y2 hy2
  have hd2b1 : G.Adj d2 b1 :=
    deg2_D_hitting_U_adj_B htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd2_ne ⟨hy2_p.1, hy2_p.2.1, hy2_p.2.2.1⟩ ⟨hb1_p.1, hb1_p.2.1, hb1_p.2.2.1⟩
      hs1d2 hs2d2 hy2_p.2.2.2.1 hy2_p.2.2.2.2 hb1_p.2.2.2.1 hb1_p.2.2.2.2 hd2y2
  have hb2s2 : G.Adj b2 s2 := (hB_sub b2 (hmB b2 pB.end_mem_support)).2.2.2.1.symm
  let q : G.Walk v s2 :=
    Walk.cons hvs1.symm (Walk.cons hs1d1
      (pM.append (Walk.cons hd2b1 (pB.append (Walk.cons hb2s2 Walk.nil)))))
  have hsup : q.support = [v, s1] ++ pM.support ++ pB.support ++ [s2] := by
    simp only [q, Walk.support_cons, Walk.support_append, Walk.support_nil,
      List.tail_cons, List.append_assoc]
    simp
  have hnd_all : ([v, s1] ++ pM.support ++ pB.support ++ [s2]).Nodup := by
    have h1 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp h; subst hs
      exact (hB_sub x (hmB x hx)).2.2.1 rfl) hndB (List.nodup_singleton s2)
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hB | h2
      · rcases hM_sub x hx with rfl | rfl | hK
        · exact hd1_not.1 (hmB _ hB)
        · exact hd2_not.1 (hmB _ hB)
        · exact Finset.disjoint_left.mp hBK_disj (hmB x hB) hK
      · have hs : x = s2 := List.mem_singleton.mp h2; subst hs
        rcases hM_sub x hx with h1' | h2' | hK
        · exact hd1_ne.2.2 h1'.symm
        · exact hd2_ne.2.2 h2'.symm
        · exact (hK_sub x hK).2.2.1 rfl) hndM h1
    have h3 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hM | h'
      · rcases hM_sub x hM with h1' | h2' | hK
        · rcases hx with rfl | rfl <;> [exact hd1_ne.1 h1'.symm; exact hd1_ne.2.1 h1'.symm]
        · rcases hx with rfl | rfl <;> [exact hd2_ne.1 h2'.symm; exact hd2_ne.2.1 h2'.symm]
        · rcases hx with rfl | rfl <;> [exact (hK_sub _ hK).1 rfl; exact (hK_sub _ hK).2.1 rfl]
      · rcases List.mem_append.mp h' with hB | h2
        · rcases hx with rfl | rfl
          · exact (hB_sub _ (hmB _ hB)).1 rfl
          · exact (hB_sub _ (hmB _ hB)).2.1 rfl
        · have hs : x = s2 := List.mem_singleton.mp h2
          rcases hx with rfl | rfl
          · exact G.ne_of_adj hvs2 hs.symm
          · exact hs12 hs)
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h2
    simpa only [List.append_assoc] using h3
  refine ⟨v, s2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | rfl | rfl | hB | hK
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inl pM.start_mem_support)
    · exact Or.inr (Or.inl pM.end_mem_support)
    · exact Or.inr (Or.inr (Or.inl (hcB x hB)))
    · exact Or.inr (Or.inl (hM_cov x hK))
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Unconditional `A1 — s1 — v — s2 — B1 — A2 — d1 — pK — d2 — B2` (Module #320):**
Closes the two-cliques `A = A1 ⊔ A2, B = B1 ⊔ B2` case with `U = K, D = {d1, d2}`! -/
theorem hamPath_of_deg2_U_two_cliques_AB {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 y1 y2 a11 a12 a21 a22 b11 b12 b21 b22 : V}
    (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hs1d1 : G.Adj s1 d1) (hs2d1 : G.Adj s2 d1)
    (hs1d2 : G.Adj s1 d2) (hs2d2 : G.Adj s2 d2)
    {A1 A2 B1 B2 K : Finset V}
    (hA_sub : ∀ x ∈ A1 ∪ A2, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x ∧ ¬ G.Adj s2 x)
    (hB_sub : ∀ x ∈ B1 ∪ B2, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s2 x ∧ ¬ G.Adj s1 x)
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x ∧ ¬ G.Adj s2 x)
    (hA12 : Disjoint A1 A2) (hB12 : Disjoint B1 B2)
    (hAB_adj : ∀ a ∈ A1 ∪ A2, ∀ b ∈ B1 ∪ B2, G.Adj a b)
    (hAK_disj : Disjoint (A1 ∪ A2) K) (hBK_disj : Disjoint (B1 ∪ B2) K)
    (hAB_disj : Disjoint (A1 ∪ A2) (B1 ∪ B2))
    (hd1_not : d1 ∉ A1 ∪ A2 ∧ d1 ∉ B1 ∪ B2 ∧ d1 ∉ K)
    (hd2_not : d2 ∉ A1 ∪ A2 ∧ d2 ∉ B1 ∪ B2 ∧ d2 ∉ K)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x = d1 ∨ x = d2 ∨
      x ∈ A1 ∨ x ∈ A2 ∨ x ∈ B1 ∨ x ∈ B2 ∨ x ∈ K)
    (hy1 : y1 ∈ K) (hd1y1 : G.Adj d1 y1)
    (hy2 : y2 ∈ K) (hd2y2 : G.Adj d2 y2)
    (pA1 : G.Walk a11 a12) (pA2 : G.Walk a21 a22)
    (pB1 : G.Walk b11 b12) (pB2 : G.Walk b21 b22) (pM : G.Walk d1 d2)
    (hnA1 : pA1.support.Nodup) (hnA2 : pA2.support.Nodup)
    (hnB1 : pB1.support.Nodup) (hnB2 : pB2.support.Nodup) (hnM : pM.support.Nodup)
    (hmA1 : ∀ x ∈ pA1.support, x ∈ A1) (hcA1 : ∀ x ∈ A1, x ∈ pA1.support)
    (hmA2 : ∀ x ∈ pA2.support, x ∈ A2) (hcA2 : ∀ x ∈ A2, x ∈ pA2.support)
    (hmB1 : ∀ x ∈ pB1.support, x ∈ B1) (hcB1 : ∀ x ∈ B1, x ∈ pB1.support)
    (hmB2 : ∀ x ∈ pB2.support, x ∈ B2) (hcB2 : ∀ x ∈ B2, x ∈ pB2.support)
    (hM_sub : ∀ x ∈ pM.support, x = d1 ∨ x = d2 ∨ x ∈ K) (hM_cov : ∀ x ∈ K, x ∈ pM.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  have ha12s1 : G.Adj a12 s1 :=
    (hA_sub a12 (Finset.mem_union_left A2 (hmA1 a12 pA1.end_mem_support))).2.2.2.1.symm
  have hs2b11 : G.Adj s2 b11 :=
    (hB_sub b11 (Finset.mem_union_left B2 (hmB1 b11 pB1.start_mem_support))).2.2.2.1
  have hb12a21 : G.Adj b12 a21 :=
    (hAB_adj a21 (Finset.mem_union_right A1 (hmA2 a21 pA2.start_mem_support))
             b12 (Finset.mem_union_left B2 (hmB1 b12 pB1.end_mem_support))).symm
  have ha22_p := hA_sub a22 (Finset.mem_union_right A1 (hmA2 a22 pA2.end_mem_support))
  have hy1_p := hK_sub y1 hy1
  have ha22d1 : G.Adj a22 d1 :=
    (deg2_D_hitting_U_adj_A htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd1_ne ⟨hy1_p.1, hy1_p.2.1, hy1_p.2.2.1⟩ ⟨ha22_p.1, ha22_p.2.1, ha22_p.2.2.1⟩
      hs1d1 hs2d1 hy1_p.2.2.2.1 hy1_p.2.2.2.2 ha22_p.2.2.2.1 ha22_p.2.2.2.2 hd1y1).symm
  have hb21_p := hB_sub b21 (Finset.mem_union_right B1 (hmB2 b21 pB2.start_mem_support))
  have hy2_p := hK_sub y2 hy2
  have hd2b21 : G.Adj d2 b21 :=
    deg2_D_hitting_U_adj_B htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd2_ne ⟨hy2_p.1, hy2_p.2.1, hy2_p.2.2.1⟩ ⟨hb21_p.1, hb21_p.2.1, hb21_p.2.2.1⟩
      hs1d2 hs2d2 hy2_p.2.2.2.1 hy2_p.2.2.2.2 hb21_p.2.2.2.1 hb21_p.2.2.2.2 hd2y2
  let q : G.Walk a11 b22 :=
    pA1.append (Walk.cons ha12s1 (Walk.cons hvs1 (Walk.cons hvs2.symm (Walk.cons hs2b11
      (pB1.append (Walk.cons hb12a21 (pA2.append (Walk.cons ha22d1 (pM.append (Walk.cons hd2b21 pB2))))))))))
  have hsup : q.support =
      pA1.support ++ [s1, v, s2] ++ pB1.support ++ pA2.support ++ pM.support ++ pB2.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, v, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
      List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs2).symm], List.nodup_singleton s2⟩⟩
  have hnd_all : (pA1.support ++ [s1, v, s2] ++ pB1.support ++ pA2.support ++ pM.support ++ pB2.support).Nodup := by
    have h1 := hd_all (fun x hx hB2 => by
      have hxB2 := Finset.mem_union_right B1 (hmB2 x hB2)
      rcases hM_sub x hx with rfl | rfl | hK
      · exact hd1_not.2.1 hxB2
      · exact hd2_not.2.1 hxB2
      · exact Finset.disjoint_left.mp hBK_disj hxB2 hK) hnM hnB2
    have h2 := hd_all (fun x hx h => by
      have hxA2 := Finset.mem_union_right A1 (hmA2 x hx)
      rcases List.mem_append.mp h with hM | hB2
      · rcases hM_sub x hM with rfl | rfl | hK
        · exact hd1_not.1 hxA2
        · exact hd2_not.1 hxA2
        · exact Finset.disjoint_left.mp hAK_disj hxA2 hK
      · exact Finset.disjoint_left.mp hAB_disj hxA2 (Finset.mem_union_right B1 (hmB2 x hB2))) hnA2 h1
    have h3 := hd_all (fun x hx h => by
      have hxB1 := Finset.mem_union_left B2 (hmB1 x hx)
      rcases List.mem_append.mp h with hA2 | h'
      · exact Finset.disjoint_left.mp hAB_disj (Finset.mem_union_right A1 (hmA2 x hA2)) hxB1
      · rcases List.mem_append.mp h' with hM | hB2
        · rcases hM_sub x hM with rfl | rfl | hK
          · exact hd1_not.2.1 hxB1
          · exact hd2_not.2.1 hxB1
          · exact Finset.disjoint_left.mp hBK_disj hxB1 hK
        · exact Finset.disjoint_left.mp hB12 (hmB1 x hx) (hmB2 x hB2)) hnB1 h2
    have h4 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hB1 | h'
      · have hp := hB_sub x (Finset.mem_union_left B2 (hmB1 x hB1))
        rcases hx with rfl | rfl | rfl <;> [exact hp.2.1 rfl; exact hp.1 rfl; exact hp.2.2.1 rfl]
      · rcases List.mem_append.mp h' with hA2 | h''
        · have hp := hA_sub x (Finset.mem_union_right A1 (hmA2 x hA2))
          rcases hx with rfl | rfl | rfl <;> [exact hp.2.1 rfl; exact hp.1 rfl; exact hp.2.2.1 rfl]
        · rcases List.mem_append.mp h'' with hM | hB2
          · rcases hM_sub x hM with h1' | h2' | hK
            · rcases hx with rfl | rfl | rfl <;>
                [exact hd1_ne.2.1 h1'.symm; exact hd1_ne.1 h1'.symm; exact hd1_ne.2.2 h1'.symm]
            · rcases hx with rfl | rfl | rfl <;>
                [exact hd2_ne.2.1 h2'.symm; exact hd2_ne.1 h2'.symm; exact hd2_ne.2.2 h2'.symm]
            · have hp := hK_sub x hK
              rcases hx with rfl | rfl | rfl <;> [exact hp.2.1 rfl; exact hp.1 rfl; exact hp.2.2.1 rfl]
          · have hp := hB_sub x (Finset.mem_union_right B1 (hmB2 x hB2))
            rcases hx with rfl | rfl | rfl <;> [exact hp.2.1 rfl; exact hp.1 rfl; exact hp.2.2.1 rfl]) hnd_mid h3
    have h5 := hd_all (fun x hx h => by
      have hxA1 := Finset.mem_union_left A2 (hmA1 x hx)
      rcases List.mem_append.mp h with hm | h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        have hp := hA_sub x hxA1
        rcases hm with rfl | rfl | rfl <;> [exact hp.2.1 rfl; exact hp.1 rfl; exact hp.2.2.1 rfl]
      · rcases List.mem_append.mp h' with hB1 | h''
        · exact Finset.disjoint_left.mp hAB_disj hxA1 (Finset.mem_union_left B2 (hmB1 x hB1))
        · rcases List.mem_append.mp h'' with hA2 | h'''
          · exact Finset.disjoint_left.mp hA12 (hmA1 x hx) (hmA2 x hA2)
          · rcases List.mem_append.mp h''' with hM | hB2
            · rcases hM_sub x hM with rfl | rfl | hK
              · exact hd1_not.1 hxA1
              · exact hd2_not.1 hxA1
              · exact Finset.disjoint_left.mp hAK_disj hxA1 hK
            · exact Finset.disjoint_left.mp hAB_disj hxA1 (Finset.mem_union_right B1 (hmB2 x hB2))) hnA1 h4
    simpa only [List.append_assoc] using h5
  refine ⟨a11, b22, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | rfl | rfl | h1 | h2 | h3 | h4 | hK
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl pM.start_mem_support))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl pM.end_mem_support))))
    · exact Or.inl (hcA1 x h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hcA2 x h2))))
    · exact Or.inr (Or.inr (Or.inl (hcB1 x h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hcB2 x h4)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hM_cov x hK)))))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2UAllFourCases
