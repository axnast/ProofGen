import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UAutoDecomp

/-!
# WOWII Conjecture 199 — A.1: Absorbing Arbitrarily Large `D_rest` With `U = K` (Module #325)

When `v` is a degree-`2` vertex (`N(v) = {s1, s2}`, `s1 ≠ s2`, `¬ G.Adj s1 s2`)
under `TreeLe G 4`, `K ⊆ U` is dominated by `d1, d2 ∈ D` (`d1 ≠ d2`), AND there
is an **arbitrarily large** `D_rest ⊆ D \ {d1, d2}` disjoint from `K`'s
neighborhood (`∀ d' ∈ D_rest, ¬ G.Adj d' y1 ∧ ¬ G.Adj d' y2`):

By **#318** (`deg2_D_hitting_U_adj_or_both_hit`), **`d1` and `d2` are adjacent to
EVERY vertex of `D_rest`!!**

Therefore, for **ANY** `A` (traceable `pA`) and `B` (traceable `pB`) with `A`
complete to `B`:
1. **`hamPath_of_deg2_U_with_DRest_traceable`**:
   **`v — s1 — pA — pB — s2 — pD — d1 — pK — d2`**
   (uses ZERO edges between `D_rest` and `A ∪ B`!).
2. **`hamPath_of_deg2_U_with_DRest_two_cliques`**:
   When `D_rest = D1 ⊔ D2` (two disjoint nonempty cliques, ZERO edges between
   `D1` and `D2`!):
   **`v — s1 — pA — pB — s2 — D1 — d1 — pK — d2 — D2`**
   is an **explicit unconditional Hamiltonian path of ALL of `G`** (using
   ZERO edges between `D1, D2` and ZERO edges between `D_rest` and `A ∪ B`!)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UWithDRest

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2DUUniversal

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Unconditional `v — s1 — pA — pB — s2 — pD — d1 — pK — d2` (Module #325):**
Absorbs an arbitrarily large traceable `D_rest` with ZERO edges between `D_rest`
and `A ∪ B`! -/
theorem hamPath_of_deg2_U_with_DRest_traceable {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 y1 a1 a2 b1 b2 r1 r2 : V}
    (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hs1d1 : G.Adj s1 d1)
    {A B K Drest : Finset V}
    (hA_sub : ∀ x ∈ A, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x)
    (hB_sub : ∀ x ∈ B, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s2 x)
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x)
    (hD_sub : ∀ x ∈ Drest, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x ∧ G.Adj s2 x ∧
      ¬ G.Adj x y1 ∧ x ≠ d1 ∧ x ≠ d2)
    (hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hAB_d : Disjoint A B) (hAK_d : Disjoint A K) (hAD_d : Disjoint A Drest)
    (hBK_d : Disjoint B K) (hBD_d : Disjoint B Drest) (hKD_d : Disjoint K Drest)
    (hd1_not : d1 ∉ A ∧ d1 ∉ B ∧ d1 ∉ K ∧ d1 ∉ Drest)
    (hd2_not : d2 ∉ A ∧ d2 ∉ B ∧ d2 ∉ K ∧ d2 ∉ Drest)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x = d1 ∨ x = d2 ∨
      x ∈ A ∨ x ∈ B ∨ x ∈ K ∨ x ∈ Drest)
    (hy1 : y1 ∈ K) (hd1y1 : G.Adj d1 y1)
    (pA : G.Walk a1 a2) (pB : G.Walk b1 b2) (pD : G.Walk r1 r2) (pM : G.Walk d1 d2)
    (hnA : pA.support.Nodup) (hnB : pB.support.Nodup)
    (hnD : pD.support.Nodup) (hnM : pM.support.Nodup)
    (hmA : ∀ x ∈ pA.support, x ∈ A) (hcA : ∀ x ∈ A, x ∈ pA.support)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support)
    (hmD : ∀ x ∈ pD.support, x ∈ Drest) (hcD : ∀ x ∈ Drest, x ∈ pD.support)
    (hM_sub : ∀ x ∈ pM.support, x = d1 ∨ x = d2 ∨ x ∈ K) (hM_cov : ∀ x ∈ K, x ∈ pM.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  have hs1a1 : G.Adj s1 a1 := (hA_sub a1 (hmA a1 pA.start_mem_support)).2.2.2
  have ha2b1 : G.Adj a2 b1 := hAB_adj a2 (hmA a2 pA.end_mem_support) b1 (hmB b1 pB.start_mem_support)
  have hb2s2 : G.Adj b2 s2 := (hB_sub b2 (hmB b2 pB.end_mem_support)).2.2.2.symm
  have hs2r1 : G.Adj s2 r1 := (hD_sub r1 (hmD r1 pD.start_mem_support)).2.2.2.2.1
  have hr2_p := hD_sub r2 (hmD r2 pD.end_mem_support)
  have hy1_p := hK_sub y1 hy1
  have hr2d1 : G.Adj r2 d1 :=
    ((deg2_D_hitting_U_adj_or_both_hit htree hr2_p.2.2.2.2.2.2.1.symm hvs1 hv_nbr
      hd1_ne ⟨hr2_p.1, hr2_p.2.1, hr2_p.2.2.1⟩ ⟨hy1_p.1, hy1_p.2.1, hy1_p.2.2.1⟩
      hs1d1 hr2_p.2.2.2.1 hy1_p.2.2.2 hd1y1).resolve_right hr2_p.2.2.2.2.2.1).symm
  let q : G.Walk v d2 :=
    Walk.cons hvs1.symm (Walk.cons hs1a1
      (pA.append (Walk.cons ha2b1 (pB.append (Walk.cons hb2s2 (Walk.cons hs2r1
        (pD.append (Walk.cons hr2d1 pM))))))))
  have hsup : q.support =
      [v, s1] ++ pA.support ++ pB.support ++ [s2] ++ pD.support ++ pM.support := by
    simp only [q, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd_all : ([v, s1] ++ pA.support ++ pB.support ++ [s2] ++ pD.support ++ pM.support).Nodup := by
    have h1 := hd_all (fun x hx hM => by
      have hxD := hmD x hx
      rcases hM_sub x hM with rfl | rfl | hK
      · exact hd1_not.2.2.2 hxD
      · exact hd2_not.2.2.2 hxD
      · exact Finset.disjoint_left.mp hKD_d hK hxD) hnD hnM
    have h2 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hD | hM
      · exact (hD_sub x (hmD x hD)).2.2.1 rfl
      · rcases hM_sub x hM with h1' | h2' | hK
        · exact hd1_ne.2.2 h1'.symm
        · exact hd2_ne.2.2 h2'.symm
        · exact (hK_sub x hK).2.2.1 rfl) (List.nodup_singleton s2) h1
    have h3 := hd_all (fun x hx h => by
      have hxB := hmB x hx
      rcases List.mem_append.mp h with hs | h'
      · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'
        exact (hB_sub x hxB).2.2.1 rfl
      · rcases List.mem_append.mp h' with hD | hM
        · exact Finset.disjoint_left.mp hBD_d hxB (hmD x hD)
        · rcases hM_sub x hM with rfl | rfl | hK
          · exact hd1_not.2.1 hxB
          · exact hd2_not.2.1 hxB
          · exact Finset.disjoint_left.mp hBK_d hxB hK) hnB h2
    have h4 := hd_all (fun x hx h => by
      have hxA := hmA x hx
      rcases List.mem_append.mp h with hB | h'
      · exact Finset.disjoint_left.mp hAB_d hxA (hmB x hB)
      · rcases List.mem_append.mp h' with hs | h''
        · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'
          exact (hA_sub x hxA).2.2.1 rfl
        · rcases List.mem_append.mp h'' with hD | hM
          · exact Finset.disjoint_left.mp hAD_d hxA (hmD x hD)
          · rcases hM_sub x hM with rfl | rfl | hK
            · exact hd1_not.1 hxA
            · exact hd2_not.1 hxA
            · exact Finset.disjoint_left.mp hAK_d hxA hK) hnA h3
    have h5 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hA | h'
      · have hp := hA_sub x (hmA x hA)
        rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
      · rcases List.mem_append.mp h' with hB | h''
        · have hp := hB_sub x (hmB x hB)
          rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
        · rcases List.mem_append.mp h'' with hs | h'''
          · have hs' : x = s2 := List.mem_singleton.mp hs
            rcases hx with rfl | rfl
            · exact G.ne_of_adj hvs2 hs'.symm
            · exact hs12 hs'
          · rcases List.mem_append.mp h''' with hD | hM
            · have hp := hD_sub x (hmD x hD)
              rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
            · rcases hM_sub x hM with h1' | h2' | hK
              · rcases hx with rfl | rfl <;> [exact hd1_ne.1 h1'.symm; exact hd1_ne.2.1 h1'.symm]
              · rcases hx with rfl | rfl <;> [exact hd2_ne.1 h2'.symm; exact hd2_ne.2.1 h2'.symm]
              · have hp := hK_sub x hK
                rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl])
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h4
    simpa only [List.append_assoc] using h5
  refine ⟨v, d2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | rfl | rfl | hA | hB | hK | hD
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr pM.start_mem_support))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr pM.end_mem_support))))
    · exact Or.inr (Or.inl (hcA x hA))
    · exact Or.inr (Or.inr (Or.inl (hcB x hB)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hM_cov x hK)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hcD x hD)))))
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Unconditional `v — s1 — pA — pB — s2 — D1 — d1 — pK — d2 — D2` (Module #325):**
Absorbs a two-clique `D_rest = D1 ⊔ D2` with ZERO edges between `D1, D2` and ZERO
edges between `D_rest` and `A ∪ B`! -/
theorem hamPath_of_deg2_U_with_DRest_two_cliques {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 y1 a1 a2 b1 b2 r11 r12 r21 r22 : V}
    (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hs1d1 : G.Adj s1 d1) (hs1d2 : G.Adj s1 d2)
    {A B K D1 D2 : Finset V}
    (hA_sub : ∀ x ∈ A, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x)
    (hB_sub : ∀ x ∈ B, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s2 x)
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x)
    (hD_sub : ∀ x ∈ D1 ∪ D2, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x ∧ G.Adj s2 x ∧
      ¬ G.Adj x y1 ∧ x ≠ d1 ∧ x ≠ d2)
    (hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hAB_d : Disjoint A B) (hAK_d : Disjoint A K) (hAD_d : Disjoint A (D1 ∪ D2))
    (hBK_d : Disjoint B K) (hBD_d : Disjoint B (D1 ∪ D2)) (hKD_d : Disjoint K (D1 ∪ D2))
    (hD12 : Disjoint D1 D2)
    (hd1_not : d1 ∉ A ∧ d1 ∉ B ∧ d1 ∉ K ∧ d1 ∉ D1 ∪ D2)
    (hd2_not : d2 ∉ A ∧ d2 ∉ B ∧ d2 ∉ K ∧ d2 ∉ D1 ∪ D2)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x = d1 ∨ x = d2 ∨
      x ∈ A ∨ x ∈ B ∨ x ∈ K ∨ x ∈ D1 ∨ x ∈ D2)
    (hy1 : y1 ∈ K) (hd1y1 : G.Adj d1 y1) (hd2y1 : G.Adj d2 y1)
    (pA : G.Walk a1 a2) (pB : G.Walk b1 b2)
    (pD1 : G.Walk r11 r12) (pD2 : G.Walk r21 r22) (pM : G.Walk d1 d2)
    (hnA : pA.support.Nodup) (hnB : pB.support.Nodup)
    (hnD1 : pD1.support.Nodup) (hnD2 : pD2.support.Nodup) (hnM : pM.support.Nodup)
    (hmA : ∀ x ∈ pA.support, x ∈ A) (hcA : ∀ x ∈ A, x ∈ pA.support)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support)
    (hmD1 : ∀ x ∈ pD1.support, x ∈ D1) (hcD1 : ∀ x ∈ D1, x ∈ pD1.support)
    (hmD2 : ∀ x ∈ pD2.support, x ∈ D2) (hcD2 : ∀ x ∈ D2, x ∈ pD2.support)
    (hM_sub : ∀ x ∈ pM.support, x = d1 ∨ x = d2 ∨ x ∈ K) (hM_cov : ∀ x ∈ K, x ∈ pM.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  have hs1a1 : G.Adj s1 a1 := (hA_sub a1 (hmA a1 pA.start_mem_support)).2.2.2
  have ha2b1 : G.Adj a2 b1 := hAB_adj a2 (hmA a2 pA.end_mem_support) b1 (hmB b1 pB.start_mem_support)
  have hb2s2 : G.Adj b2 s2 := (hB_sub b2 (hmB b2 pB.end_mem_support)).2.2.2.symm
  have hs2r11 : G.Adj s2 r11 :=
    (hD_sub r11 (Finset.mem_union_left D2 (hmD1 r11 pD1.start_mem_support))).2.2.2.2.1
  have hr12_p := hD_sub r12 (Finset.mem_union_left D2 (hmD1 r12 pD1.end_mem_support))
  have hr21_p := hD_sub r21 (Finset.mem_union_right D1 (hmD2 r21 pD2.start_mem_support))
  have hy1_p := hK_sub y1 hy1
  have hr12d1 : G.Adj r12 d1 :=
    ((deg2_D_hitting_U_adj_or_both_hit htree hr12_p.2.2.2.2.2.2.1.symm hvs1 hv_nbr
      hd1_ne ⟨hr12_p.1, hr12_p.2.1, hr12_p.2.2.1⟩ ⟨hy1_p.1, hy1_p.2.1, hy1_p.2.2.1⟩
      hs1d1 hr12_p.2.2.2.1 hy1_p.2.2.2 hd1y1).resolve_right hr12_p.2.2.2.2.2.1).symm
  have hd2r21 : G.Adj d2 r21 :=
    (deg2_D_hitting_U_adj_or_both_hit htree hr21_p.2.2.2.2.2.2.2.symm hvs1 hv_nbr
      hd2_ne ⟨hr21_p.1, hr21_p.2.1, hr21_p.2.2.1⟩ ⟨hy1_p.1, hy1_p.2.1, hy1_p.2.2.1⟩
      hs1d2 hr21_p.2.2.2.1 hy1_p.2.2.2 hd2y1).resolve_right hr21_p.2.2.2.2.2.1
  let q : G.Walk v r22 :=
    Walk.cons hvs1.symm (Walk.cons hs1a1
      (pA.append (Walk.cons ha2b1 (pB.append (Walk.cons hb2s2 (Walk.cons hs2r11
        (pD1.append (Walk.cons hr12d1 (pM.append (Walk.cons hd2r21 pD2))))))))))
  have hsup : q.support =
      [v, s1] ++ pA.support ++ pB.support ++ [s2] ++ pD1.support ++ pM.support ++ pD2.support := by
    simp only [q, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd_all :
      ([v, s1] ++ pA.support ++ pB.support ++ [s2] ++ pD1.support ++ pM.support ++ pD2.support).Nodup := by
    have h1 := hd_all (fun x hx hD2 => by
      have hxD2 := Finset.mem_union_right D1 (hmD2 x hD2)
      rcases hM_sub x hx with rfl | rfl | hK
      · exact hd1_not.2.2.2 hxD2
      · exact hd2_not.2.2.2 hxD2
      · exact Finset.disjoint_left.mp hKD_d hK hxD2) hnM hnD2
    have h2 := hd_all (fun x hx h => by
      have hxD1 := Finset.mem_union_left D2 (hmD1 x hx)
      rcases List.mem_append.mp h with hM | hD2
      · rcases hM_sub x hM with rfl | rfl | hK
        · exact hd1_not.2.2.2 hxD1
        · exact hd2_not.2.2.2 hxD1
        · exact Finset.disjoint_left.mp hKD_d hK hxD1
      · exact Finset.disjoint_left.mp hD12 (hmD1 x hx) (hmD2 x hD2)) hnD1 h1
    have h3 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hD1 | h'
      · exact (hD_sub x (Finset.mem_union_left D2 (hmD1 x hD1))).2.2.1 rfl
      · rcases List.mem_append.mp h' with hM | hD2
        · rcases hM_sub x hM with h1' | h2' | hK
          · exact hd1_ne.2.2 h1'.symm
          · exact hd2_ne.2.2 h2'.symm
          · exact (hK_sub x hK).2.2.1 rfl
        · exact (hD_sub x (Finset.mem_union_right D1 (hmD2 x hD2))).2.2.1 rfl)
      (List.nodup_singleton s2) h2
    have h4 := hd_all (fun x hx h => by
      have hxB := hmB x hx
      rcases List.mem_append.mp h with hs | h'
      · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'
        exact (hB_sub x hxB).2.2.1 rfl
      · rcases List.mem_append.mp h' with hD1 | h''
        · exact Finset.disjoint_left.mp hBD_d hxB (Finset.mem_union_left D2 (hmD1 x hD1))
        · rcases List.mem_append.mp h'' with hM | hD2
          · rcases hM_sub x hM with rfl | rfl | hK
            · exact hd1_not.2.1 hxB
            · exact hd2_not.2.1 hxB
            · exact Finset.disjoint_left.mp hBK_d hxB hK
          · exact Finset.disjoint_left.mp hBD_d hxB (Finset.mem_union_right D1 (hmD2 x hD2))) hnB h3
    have h5 := hd_all (fun x hx h => by
      have hxA := hmA x hx
      rcases List.mem_append.mp h with hB | h'
      · exact Finset.disjoint_left.mp hAB_d hxA (hmB x hB)
      · rcases List.mem_append.mp h' with hs | h''
        · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'
          exact (hA_sub x hxA).2.2.1 rfl
        · rcases List.mem_append.mp h'' with hD1 | h'''
          · exact Finset.disjoint_left.mp hAD_d hxA (Finset.mem_union_left D2 (hmD1 x hD1))
          · rcases List.mem_append.mp h''' with hM | hD2
            · rcases hM_sub x hM with rfl | rfl | hK
              · exact hd1_not.1 hxA
              · exact hd2_not.1 hxA
              · exact Finset.disjoint_left.mp hAK_d hxA hK
            · exact Finset.disjoint_left.mp hAD_d hxA (Finset.mem_union_right D1 (hmD2 x hD2))) hnA h4
    have h6 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hA | h'
      · have hp := hA_sub x (hmA x hA)
        rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
      · rcases List.mem_append.mp h' with hB | h''
        · have hp := hB_sub x (hmB x hB)
          rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
        · rcases List.mem_append.mp h'' with hs | h'''
          · have hs' : x = s2 := List.mem_singleton.mp hs
            rcases hx with rfl | rfl
            · exact G.ne_of_adj hvs2 hs'.symm
            · exact hs12 hs'
          · rcases List.mem_append.mp h''' with hD1 | h''''
            · have hp := hD_sub x (Finset.mem_union_left D2 (hmD1 x hD1))
              rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
            · rcases List.mem_append.mp h'''' with hM | hD2
              · rcases hM_sub x hM with h1' | h2' | hK
                · rcases hx with rfl | rfl <;> [exact hd1_ne.1 h1'.symm; exact hd1_ne.2.1 h1'.symm]
                · rcases hx with rfl | rfl <;> [exact hd2_ne.1 h2'.symm; exact hd2_ne.2.1 h2'.symm]
                · have hp := hK_sub x hK
                  rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
              · have hp := hD_sub x (Finset.mem_union_right D1 (hmD2 x hD2))
                rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl])
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h5
    simpa only [List.append_assoc] using h6
  refine ⟨v, r22, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | rfl | rfl | hA | hB | hK | h1 | h2
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl pM.start_mem_support)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl pM.end_mem_support)))))
    · exact Or.inr (Or.inl (hcA x hA))
    · exact Or.inr (Or.inr (Or.inl (hcB x hB)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hM_cov x hK))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hcD1 x h1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hcD2 x h2))))))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2UWithDRest
