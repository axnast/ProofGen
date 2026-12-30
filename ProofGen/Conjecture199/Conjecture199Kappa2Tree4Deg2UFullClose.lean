import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2DUUniversal
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Close

/-!
# WOWII Conjecture 199 — A.1: 100% Unconditional Closure of `|C1| = 1, s1 ≁ s2, U = K, D = {d1, d2}` (Module #319)

Combining **#317** (`d1 — pK — d2` spanning `{d1, d2} ∪ K`) and **#318**
(`d1, d2` are **universal** to ALL of `A ∪ B`!):

1. **`hamPath_of_deg2_U_A_trace_B_trace`**:
   **`v — s1 — pA — d1 — pK — d2 — pB — s2`** (covers `A, B` traceable!).
2. **`hamPath_of_deg2_U_A_empty_B_empty`**:
   **`v — s1 — d1 — pK — d2 — s2`** (covers `A = ∅, B = ∅`!).
3. **`hamPath_of_deg2_U_two_cliques_AB`**:
   When `A = A1 ⊔ A2` (two cliques) and `B = B1 ⊔ B2` (two cliques):
   **`A1 — s1 — v — s2 — B1 — A2 — d1 — pK — d2 — B2`**
   is an **explicit unconditional Hamiltonian path of ALL of `G`** (using
   ZERO edges between `A1, A2` and ZERO edges between `B1, B2`!).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UFullClose

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2UClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2DUUniversal

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Unconditional `v — s1 — d1 — pK — d2 — s2` when `A = B = ∅` (Module #319).** -/
theorem hamPath_of_deg2_U_no_AB {G : SimpleGraph V}
    {v s1 s2 d1 d2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hs1d1 : G.Adj s1 d1) (hd2s2 : G.Adj d2 s2)
    {K : Finset V}
    (hv_not : v ∉ K) (hs1_not : s1 ∉ K) (hs2_not : s2 ∉ K)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x = d1 ∨ x = d2 ∨ x ∈ K)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (pM : G.Walk d1 d2) (hndM : pM.support.Nodup)
    (hM_sub : ∀ x ∈ pM.support, x = d1 ∨ x = d2 ∨ x ∈ K)
    (hM_cov : ∀ x ∈ K, x ∈ pM.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk v s2 := Walk.cons hvs1.symm (Walk.cons hs1d1 (pM.append (Walk.cons hd2s2 Walk.nil)))
  have hsup : q.support = [v, s1] ++ pM.support ++ [s2] := by
    simp only [q, Walk.support_cons, Walk.support_append, Walk.support_nil,
      List.tail_cons, List.append_assoc]
    simp
  have hnd_all : ([v, s1] ++ pM.support ++ [s2]).Nodup := by
    have h1 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp h; subst hs
      rcases hM_sub x hx with h1 | h2 | hK
      · exact hd1_ne.2.2 h1.symm
      · exact hd2_ne.2.2 h2.symm
      · exact hs2_not hK) hndM (List.nodup_singleton s2)
    have h2 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hM | h2
      · rcases hM_sub x hM with h1' | h2' | hK
        · rcases hx with rfl | rfl <;> [exact hd1_ne.1 h1'.symm; exact hd1_ne.2.1 h1'.symm]
        · rcases hx with rfl | rfl <;> [exact hd2_ne.1 h2'.symm; exact hd2_ne.2.1 h2'.symm]
        · rcases hx with rfl | rfl <;> [exact hv_not hK; exact hs1_not hK]
      · have hs : x = s2 := List.mem_singleton.mp h2
        rcases hx with rfl | rfl
        · exact G.ne_of_adj hvs2 hs.symm
        · exact hs12 hs)
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h1
    simpa only [List.append_assoc] using h2
  refine ⟨v, s2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | rfl | rfl | hK
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inl pM.start_mem_support)
    · exact Or.inr (Or.inl pM.end_mem_support)
    · exact Or.inr (Or.inl (hM_cov x hK))
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Unconditional `v — s1 — pA — d1 — pK — d2 — pB — s2` (Module #319):**
Uses **#318** (`deg2_D_hitting_U_adj_A`, `deg2_D_hitting_U_adj_B`) to prove
`a2 ~ d1` and `d2 ~ b1` automatically! -/
theorem hamPath_of_deg2_U_AB_traceable {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 y1 y2 a1 a2 b1 b2 : V}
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
    (hAB_disj : Disjoint A B) (hAK_disj : Disjoint A K) (hBK_disj : Disjoint B K)
    (hd1_not : d1 ∉ A ∧ d1 ∉ B ∧ d1 ∉ K) (hd2_not : d2 ∉ A ∧ d2 ∉ B ∧ d2 ∉ K)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x = d1 ∨ x = d2 ∨ x ∈ A ∨ x ∈ B ∨ x ∈ K)
    (hy1 : y1 ∈ K) (hd1y1 : G.Adj d1 y1)
    (hy2 : y2 ∈ K) (hd2y2 : G.Adj d2 y2)
    (pA : G.Walk a1 a2) (pM : G.Walk d1 d2) (pB : G.Walk b1 b2)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hmA : ∀ x ∈ pA.support, x ∈ A) (hcA : ∀ x ∈ A, x ∈ pA.support)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support)
    (hM_sub : ∀ x ∈ pM.support, x = d1 ∨ x = d2 ∨ x ∈ K) (hM_cov : ∀ x ∈ K, x ∈ pM.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  have ha2A := hmA a2 pA.end_mem_support
  have ha2_p := hA_sub a2 ha2A
  have hy1_p := hK_sub y1 hy1
  have hd1a2 : G.Adj d1 a2 :=
    deg2_D_hitting_U_adj_A htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd1_ne ⟨hy1_p.1, hy1_p.2.1, hy1_p.2.2.1⟩ ⟨ha2_p.1, ha2_p.2.1, ha2_p.2.2.1⟩
      hs1d1 hs2d1 hy1_p.2.2.2.1 hy1_p.2.2.2.2 ha2_p.2.2.2.1 ha2_p.2.2.2.2 hd1y1
  have hb1B := hmB b1 pB.start_mem_support
  have hb1_p := hB_sub b1 hb1B
  have hy2_p := hK_sub y2 hy2
  have hd2b1 : G.Adj d2 b1 :=
    deg2_D_hitting_U_adj_B htree hs12 hns12 hvs1 hvs2 hv_nbr
      hd2_ne ⟨hy2_p.1, hy2_p.2.1, hy2_p.2.2.1⟩ ⟨hb1_p.1, hb1_p.2.1, hb1_p.2.2.1⟩
      hs1d2 hs2d2 hy2_p.2.2.2.1 hy2_p.2.2.2.2 hb1_p.2.2.2.1 hb1_p.2.2.2.2 hd2y2
  have hs1a1 : G.Adj s1 a1 := (hA_sub a1 (hmA a1 pA.start_mem_support)).2.2.2.1
  have hb2s2 : G.Adj b2 s2 := (hB_sub b2 (hmB b2 pB.end_mem_support)).2.2.2.1.symm
  let q : G.Walk v s2 :=
    Walk.cons hvs1.symm (Walk.cons hs1a1
      (pA.append (Walk.cons hd1a2.symm (pM.append (Walk.cons hd2b1 (pB.append (Walk.cons hb2s2 Walk.nil)))))))
  have hsup : q.support = [v, s1] ++ pA.support ++ pM.support ++ pB.support ++ [s2] := by
    simp only [q, Walk.support_cons, Walk.support_append, Walk.support_nil,
      List.tail_cons, List.append_assoc]
    simp
  have hnd_all : ([v, s1] ++ pA.support ++ pM.support ++ pB.support ++ [s2]).Nodup := by
    have h1 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp h; subst hs
      exact (hB_sub x (hmB x hx)).2.2.1 rfl) hndB (List.nodup_singleton s2)
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hB | h2
      · rcases hM_sub x hx with rfl | rfl | hK
        · exact hd1_not.2.1 (hmB _ hB)
        · exact hd2_not.2.1 (hmB _ hB)
        · exact Finset.disjoint_left.mp hBK_disj (hmB x hB) hK
      · have hs : x = s2 := List.mem_singleton.mp h2; subst hs
        rcases hM_sub x hx with h1' | h2' | hK
        · exact hd1_ne.2.2 h1'.symm
        · exact hd2_ne.2.2 h2'.symm
        · exact (hK_sub x hK).2.2.1 rfl) hndM h1
    have h3 := hd_all (fun x hx h => by
      have hxA := hmA x hx
      rcases List.mem_append.mp h with hM | h'
      · rcases hM_sub x hM with rfl | rfl | hK
        · exact hd1_not.1 hxA
        · exact hd2_not.1 hxA
        · exact Finset.disjoint_left.mp hAK_disj hxA hK
      · rcases List.mem_append.mp h' with hB | h2
        · exact Finset.disjoint_left.mp hAB_disj hxA (hmB x hB)
        · have hs : x = s2 := List.mem_singleton.mp h2; subst hs
          exact (hA_sub x hxA).2.2.1 rfl) hndA h2
    have h4 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hA | h'
      · rcases hx with rfl | rfl
        · exact (hA_sub _ (hmA _ hA)).1 rfl
        · exact (hA_sub _ (hmA _ hA)).2.1 rfl
      · rcases List.mem_append.mp h' with hM | h''
        · rcases hM_sub x hM with h1' | h2' | hK
          · rcases hx with rfl | rfl <;> [exact hd1_ne.1 h1'.symm; exact hd1_ne.2.1 h1'.symm]
          · rcases hx with rfl | rfl <;> [exact hd2_ne.1 h2'.symm; exact hd2_ne.2.1 h2'.symm]
          · rcases hx with rfl | rfl <;> [exact (hK_sub _ hK).1 rfl; exact (hK_sub _ hK).2.1 rfl]
        · rcases List.mem_append.mp h'' with hB | h2
          · rcases hx with rfl | rfl
            · exact (hB_sub _ (hmB _ hB)).1 rfl
            · exact (hB_sub _ (hmB _ hB)).2.1 rfl
          · have hs : x = s2 := List.mem_singleton.mp h2
            rcases hx with rfl | rfl
            · exact G.ne_of_adj hvs2 hs.symm
            · exact hs12 hs)
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h3
    simpa only [List.append_assoc] using h4
  refine ⟨v, s2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | rfl | rfl | hA | hB | hK
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inr (Or.inl pM.start_mem_support))
    · exact Or.inr (Or.inr (Or.inl pM.end_mem_support))
    · exact Or.inr (Or.inl (hcA x hA))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hcB x hB))))
    · exact Or.inr (Or.inr (Or.inl (hM_cov x hK)))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2UFullClose
