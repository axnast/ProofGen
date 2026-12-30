import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UMixedClose

/-!
# WOWII Conjecture 199 — A.1: Mirror Mixed `U = K, D = {d1, d2}` Case (Module #322)

Exact mirror of **Module #321**: when `A` is traceable and `B = B1 ⊔ B2`
(two disjoint nonempty cliques),
  **`v — s1 — pA — B1 — d1 — pK — d2 — B2 — s2`**
is an **explicit unconditional Hamiltonian path of ALL of `G`** (using **#318**
`deg2_D_hitting_U_adj_B` and **#268** `A` complete to `B`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UMixedMirror

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2DUUniversal

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Unconditional `v — s1 — pA — B1 — d1 — pK — d2 — B2 — s2` (Module #322).** -/
theorem hamPath_of_deg2_U_A_traceable_B_two_cliques {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 y1 y2 a1 a2 b11 b12 b21 b22 : V}
    (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hs1d1 : G.Adj s1 d1) (hs2d1 : G.Adj s2 d1)
    (hs1d2 : G.Adj s1 d2) (hs2d2 : G.Adj s2 d2)
    {A B1 B2 K : Finset V}
    (hA_sub : ∀ x ∈ A, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x ∧ ¬ G.Adj s2 x)
    (hB_sub : ∀ x ∈ B1 ∪ B2, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s2 x ∧ ¬ G.Adj s1 x)
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x ∧ ¬ G.Adj s2 x)
    (hB12 : Disjoint B1 B2)
    (hAB_adj : ∀ a ∈ A, ∀ b ∈ B1 ∪ B2, G.Adj a b)
    (hAK_disj : Disjoint A K) (hBK_disj : Disjoint (B1 ∪ B2) K)
    (hAB_disj : Disjoint A (B1 ∪ B2))
    (hd1_not : d1 ∉ A ∧ d1 ∉ B1 ∪ B2 ∧ d1 ∉ K)
    (hd2_not : d2 ∉ A ∧ d2 ∉ B1 ∪ B2 ∧ d2 ∉ K)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x = d1 ∨ x = d2 ∨
      x ∈ A ∨ x ∈ B1 ∨ x ∈ B2 ∨ x ∈ K)
    (hy1 : y1 ∈ K) (hd1y1 : G.Adj d1 y1)
    (hy2 : y2 ∈ K) (hd2y2 : G.Adj d2 y2)
    (pA : G.Walk a1 a2) (pB1 : G.Walk b11 b12)
    (pM : G.Walk d1 d2) (pB2 : G.Walk b21 b22)
    (hnA : pA.support.Nodup) (hnB1 : pB1.support.Nodup)
    (hnM : pM.support.Nodup) (hnB2 : pB2.support.Nodup)
    (hmA : ∀ x ∈ pA.support, x ∈ A) (hcA : ∀ x ∈ A, x ∈ pA.support)
    (hmB1 : ∀ x ∈ pB1.support, x ∈ B1) (hcB1 : ∀ x ∈ B1, x ∈ pB1.support)
    (hmB2 : ∀ x ∈ pB2.support, x ∈ B2) (hcB2 : ∀ x ∈ B2, x ∈ pB2.support)
    (hM_sub : ∀ x ∈ pM.support, x = d1 ∨ x = d2 ∨ x ∈ K) (hM_cov : ∀ x ∈ K, x ∈ pM.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  have hs1a1 : G.Adj s1 a1 := (hA_sub a1 (hmA a1 pA.start_mem_support)).2.2.2.1
  have ha2b11 : G.Adj a2 b11 :=
    hAB_adj a2 (hmA a2 pA.end_mem_support) b11 (Finset.mem_union_left B2 (hmB1 b11 pB1.start_mem_support))
  have hb12_p := hB_sub b12 (Finset.mem_union_left B2 (hmB1 b12 pB1.end_mem_support))
  have hy1_p := hK_sub y1 hy1
  have hb12d1 : G.Adj b12 d1 :=
    (deg2_D_hitting_U_adj_B htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd1_ne ⟨hy1_p.1, hy1_p.2.1, hy1_p.2.2.1⟩ ⟨hb12_p.1, hb12_p.2.1, hb12_p.2.2.1⟩
      hs1d1 hs2d1 hy1_p.2.2.2.1 hy1_p.2.2.2.2 hb12_p.2.2.2.1 hb12_p.2.2.2.2 hd1y1).symm
  have hb21_p := hB_sub b21 (Finset.mem_union_right B1 (hmB2 b21 pB2.start_mem_support))
  have hy2_p := hK_sub y2 hy2
  have hd2b21 : G.Adj d2 b21 :=
    deg2_D_hitting_U_adj_B htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd2_ne ⟨hy2_p.1, hy2_p.2.1, hy2_p.2.2.1⟩ ⟨hb21_p.1, hb21_p.2.1, hb21_p.2.2.1⟩
      hs1d2 hs2d2 hy2_p.2.2.2.1 hy2_p.2.2.2.2 hb21_p.2.2.2.1 hb21_p.2.2.2.2 hd2y2
  have hb22s2 : G.Adj b22 s2 :=
    (hB_sub b22 (Finset.mem_union_right B1 (hmB2 b22 pB2.end_mem_support))).2.2.2.1.symm
  let q : G.Walk v s2 :=
    Walk.cons hvs1.symm (Walk.cons hs1a1
      (pA.append (Walk.cons ha2b11 (pB1.append (Walk.cons hb12d1
        (pM.append (Walk.cons hd2b21 (pB2.append (Walk.cons hb22s2 Walk.nil)))))))))
  have hsup : q.support =
      [v, s1] ++ pA.support ++ pB1.support ++ pM.support ++ pB2.support ++ [s2] := by
    simp only [q, Walk.support_cons, Walk.support_append, Walk.support_nil,
      List.tail_cons, List.append_assoc]
    simp
  have hnd_all : ([v, s1] ++ pA.support ++ pB1.support ++ pM.support ++ pB2.support ++ [s2]).Nodup := by
    have h1 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp h; subst hs
      exact (hB_sub x (Finset.mem_union_right B1 (hmB2 x hx))).2.2.1 rfl) hnB2 (List.nodup_singleton s2)
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hB2 | h2
      · have hxB2 := Finset.mem_union_right B1 (hmB2 x hB2)
        rcases hM_sub x hx with rfl | rfl | hK
        · exact hd1_not.2.1 hxB2
        · exact hd2_not.2.1 hxB2
        · exact Finset.disjoint_left.mp hBK_disj hxB2 hK
      · have hs : x = s2 := List.mem_singleton.mp h2; subst hs
        rcases hM_sub x hx with h1' | h2' | hK
        · exact hd1_ne.2.2 h1'.symm
        · exact hd2_ne.2.2 h2'.symm
        · exact (hK_sub x hK).2.2.1 rfl) hnM h1
    have h3 := hd_all (fun x hx h => by
      have hxB1 := Finset.mem_union_left B2 (hmB1 x hx)
      rcases List.mem_append.mp h with hM | h'
      · rcases hM_sub x hM with rfl | rfl | hK
        · exact hd1_not.2.1 hxB1
        · exact hd2_not.2.1 hxB1
        · exact Finset.disjoint_left.mp hBK_disj hxB1 hK
      · rcases List.mem_append.mp h' with hB2 | h2
        · exact Finset.disjoint_left.mp hB12 (hmB1 x hx) (hmB2 x hB2)
        · have hs : x = s2 := List.mem_singleton.mp h2; subst hs
          exact (hB_sub x hxB1).2.2.1 rfl) hnB1 h2
    have h4 := hd_all (fun x hx h => by
      have hxA := hmA x hx
      rcases List.mem_append.mp h with hB1 | h'
      · exact Finset.disjoint_left.mp hAB_disj hxA (Finset.mem_union_left B2 (hmB1 x hB1))
      · rcases List.mem_append.mp h' with hM | h''
        · rcases hM_sub x hM with rfl | rfl | hK
          · exact hd1_not.1 hxA
          · exact hd2_not.1 hxA
          · exact Finset.disjoint_left.mp hAK_disj hxA hK
        · rcases List.mem_append.mp h'' with hB2 | h2
          · exact Finset.disjoint_left.mp hAB_disj hxA (Finset.mem_union_right B1 (hmB2 x hB2))
          · have hs : x = s2 := List.mem_singleton.mp h2; subst hs
            exact (hA_sub x hxA).2.2.1 rfl) hnA h3
    have h5 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hA | h'
      · have hp := hA_sub x (hmA x hA)
        rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
      · rcases List.mem_append.mp h' with hB1 | h''
        · have hp := hB_sub x (Finset.mem_union_left B2 (hmB1 x hB1))
          rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
        · rcases List.mem_append.mp h'' with hM | h'''
          · rcases hM_sub x hM with h1' | h2' | hK
            · rcases hx with rfl | rfl <;> [exact hd1_ne.1 h1'.symm; exact hd1_ne.2.1 h1'.symm]
            · rcases hx with rfl | rfl <;> [exact hd2_ne.1 h2'.symm; exact hd2_ne.2.1 h2'.symm]
            · have hp := hK_sub x hK
              rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
          · rcases List.mem_append.mp h''' with hB2 | h2
            · have hp := hB_sub x (Finset.mem_union_right B1 (hmB2 x hB2))
              rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
            · have hs : x = s2 := List.mem_singleton.mp h2
              rcases hx with rfl | rfl
              · exact G.ne_of_adj hvs2 hs.symm
              · exact hs12 hs)
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h4
    simpa only [List.append_assoc] using h5
  refine ⟨v, s2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | rfl | rfl | hA | h1 | h2 | hK
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inr (Or.inr (Or.inl pM.start_mem_support)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl pM.end_mem_support)))
    · exact Or.inr (Or.inl (hcA x hA))
    · exact Or.inr (Or.inr (Or.inl (hcB1 x h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hcB2 x h2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hM_cov x hK))))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2UMixedMirror
