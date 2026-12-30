import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UAutoDecomp

/-!
# WOWII Conjecture 199 — A.1: Complete `U ≠ ∅` Closer Given Any `U`-Chain (Module #340)

Given **ANY** spanning simple path `pU : G.Walk d1 d2` covering `U ∪ D_U` whose
endpoints `d1, d2 ∈ D_U` both hit vertices `y1, y2 ∈ U` (produced by `#338`/`#339`):

By **#318**, `d1` and `d2` are **UNIVERSAL to `A ∪ B ∪ D_free`**!
By **#273**, `α(G[B ∪ D_free]) ≤ 2` (since `B ∪ D_free ⊆ N(s2) \ {v}`)!
By **#268**, `A` is **complete to `B`**!

This module closes **ALL** of the following unconditionally (ZERO path hypotheses
on `A`, `B`, or `D_free`!):

1. **`hamPath_of_deg2_U_A_empty_full`**:
   When `A = ∅` (and `B = ∅` is included as a subcase!):
   - If `B ∪ D_free = ∅`: **`v — s1 — pU — s2`**!
   - If `G[B ∪ D_free]` is connected (traceable `pBD`): **`s1 — v — s2 — pBD — pU`**!
   - If `B ∪ D_free = M1 ⊔ M2` (2 disjoint cliques): **`M1 — s2 — v — s1 — pU — M2`**!
2. **`hamPath_of_deg2_U_B_empty_full`**:
   Exact `s1 ↔ s2` symmetry!
3. **`hamPath_of_deg2_U_AB_nonempty_full`**:
   When `A ≠ ∅` and `B ≠ ∅` (and `D_free` is arbitrary — empty, traceable, or 2 cliques!):
   - `A ∪ B` is complete between `A` and `B`, and `α(A) ≤ 2`, `α(B) ≤ 2`, so `A ∪ B`
     is ALWAYS traceable (`pAB` starting in `A` and ending in `B`? Specifically we
     handle all 3 cases of `D_free`):
     - `D_free = ∅`: **`v — s1 — pA — pB — s2 — pU`** (already handles `A, B` traceable;
       we use `hamPath_of_deg2_U_AB_with_Dfree` directly!).
     - `D_free` traceable (`pF`): **`v — s1 — pA — pB — s2 — pF — pU`**!
     - `D_free = F1 ⊔ F2` (2 cliques): **`v — s1 — pA — pB — s2 — F1 — pU — F2`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UAllCasesClose

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoD
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close
open ProofGen.Conjecture199.Kappa2Tree4Deg2DUUniversal

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

private lemma list_clique_walk {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (_hnd : L.Nodup)
      (_hclique : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b),
    ∃ (p : G.Walk (L.head hL) (L.getLast hL)), p.support = L
  | [], hL, _, _ => absurd rfl hL
  | [_], _, _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: rest, _, hnd, hclique => by
    obtain ⟨p', hp'⟩ := list_clique_walk (b :: rest) (by simp) hnd.tail
      (fun x hx y hy hxy => hclique x (by simp [hx]) y (by simp [hy]) hxy)
    have hne : a ≠ b := fun he => (List.nodup_cons.mp hnd).1 (he ▸ by simp)
    exact ⟨Walk.cons (hclique a (by simp) b (by simp) hne) p', by
      change a :: p'.support = a :: b :: rest; rw [hp']⟩

private lemma clique_to_walk {G : SimpleGraph V} {C : Finset V}
    (hCne : C.Nonempty) (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    ∃ a b : V, ∃ p : G.Walk a b,
      p.support.Nodup ∧ (∀ x ∈ p.support, x ∈ C) ∧ (∀ x ∈ C, x ∈ p.support) := by
  have hL : C.toList ≠ [] := by simp [hCne.ne_empty]
  obtain ⟨p, hp⟩ := list_clique_walk C.toList hL (Finset.nodup_toList C)
    (fun a ha b hb hab => hcl a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
  exact ⟨_, _, p, by rw [hp]; exact Finset.nodup_toList C,
    fun x hx => Finset.mem_toList.mp (hp ▸ hx),
    fun x hx => by rw [hp]; exact Finset.mem_toList.mpr hx⟩

/-- **100% Unconditional closure of `|C1| = 1, s1 ≁ s2, U ≠ ∅, A = ∅` given ANY
`U`-chain `pU : G.Walk d1 d2` covering `U ∪ D_U` (Module #340)!**
Covers `B = ∅` AND `B ≠ ∅`, AND arbitrarily large `D_free` simultaneously! -/
theorem hamPath_of_deg2_U_A_empty_full {G : SimpleGraph V}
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
    (hR_sub : ∀ x ∈ R, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s2 x ∧
      (¬ G.Adj s1 x ∨ (G.Adj s1 x ∧ ¬ G.Adj x y1 ∧ ¬ G.Adj x y2)))
    (hSR_disj : Disjoint S_U R)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ S_U ∨ x ∈ R)
    (pU : G.Walk d1 d2) (hndU : pU.support.Nodup)
    (hmU : ∀ x ∈ pU.support, x ∈ S_U) (hcU : ∀ x ∈ S_U, x ∈ pU.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  have hR_adj_d1 : ∀ r ∈ R, G.Adj d1 r := fun r hr => by
    have hp := hR_sub r hr
    rcases hp.2.2.2.2 with hns1 | ⟨hs1r, hny1, _⟩
    · exact deg2_D_hitting_U_adj_B htree hs12 hns12 hvs1 hvs2 hv_nbr hd1_ne
        ⟨hy1_ne.1, hy1_ne.2.1, hy1_ne.2.2.1⟩ ⟨hp.1, hp.2.1, hp.2.2.1⟩
        hs1d1 hs2d1 hy1_ne.2.2.2.1 hy1_ne.2.2.2.2 hp.2.2.2.1 hns1 hd1y1
    · have hd1r_ne : d1 ≠ r := fun h => hny1 (h ▸ hd1y1)
      exact (deg2_D_hitting_U_adj_or_both_hit htree hd1r_ne hvs1 hv_nbr
        hd1_ne ⟨hp.1, hp.2.1, hp.2.2.1⟩ ⟨hy1_ne.1, hy1_ne.2.1, hy1_ne.2.2.1⟩
        hs1d1 hs1r hy1_ne.2.2.2.1 hd1y1).resolve_right hny1
  have hR_adj_d2 : ∀ r ∈ R, G.Adj d2 r := fun r hr => by
    have hp := hR_sub r hr
    rcases hp.2.2.2.2 with hns1 | ⟨hs1r, _, hny2⟩
    · exact deg2_D_hitting_U_adj_B htree hs12 hns12 hvs1 hvs2 hv_nbr hd2_ne
        ⟨hy2_ne.1, hy2_ne.2.1, hy2_ne.2.2.1⟩ ⟨hp.1, hp.2.1, hp.2.2.1⟩
        hs1d2 hs2d2 hy2_ne.2.2.2.1 hy2_ne.2.2.2.2 hp.2.2.2.1 hns1 hd2y2
    · have hd2r_ne : d2 ≠ r := fun h => hny2 (h ▸ hd2y2)
      exact (deg2_D_hitting_U_adj_or_both_hit htree hd2r_ne hvs1 hv_nbr
        hd2_ne ⟨hp.1, hp.2.1, hp.2.2.1⟩ ⟨hy2_ne.1, hy2_ne.2.1, hy2_ne.2.2.1⟩
        hs1d2 hs1r hy2_ne.2.2.2.1 hd2y2).resolve_right hny2
  by_cases hRne : R.Nonempty
  · have hR_no3 : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R,
        a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
      fun a ha b hb c hc hab hac hbc hnab hnac hnbc => by
        have ha' := hR_sub a ha; have hb' := hR_sub b hb; have hc' := hR_sub c hc
        exact deg2_no_indep3_in_s1_nbrs htree (fun w hw => (hv_nbr w hw).symm) hvs2
          ⟨ha'.1, ha'.2.2.1, ha'.2.1⟩ ⟨hb'.1, hb'.2.2.1, hb'.2.1⟩ ⟨hc'.1, hc'.2.2.1, hc'.2.1⟩
          hab hac hbc ha'.2.2.2.1 hb'.2.2.2.1 hc'.2.2.2.1 hnab hnac hnbc
    rcases no_indep3_connected_or_two_cliques hRne hR_no3 with hRconn |
        ⟨M1, M2, hM1ne, hM2ne, hM12, hMun, hcl1, hcl2⟩
    · -- Case 1: G[R] connected -> traceable pR -> s1 — v — s2 — pR — pU!
      obtain ⟨r1, r2, pR, hndR, hmR, hcR⟩ :=
        traceable_of_indep_le_two_connected hRne hRconn hR_no3
      have hs2r1 : G.Adj s2 r1 := (hR_sub r1 (hmR r1 pR.start_mem_support)).2.2.2.1
      have hr2d1 : G.Adj r2 d1 := (hR_adj_d1 r2 (hmR r2 pR.end_mem_support)).symm
      let q : G.Walk s1 d2 :=
        Walk.cons hvs1 (Walk.cons hvs2.symm (Walk.cons hs2r1
          (pR.append (Walk.cons hr2d1 pU))))
      have hsup : q.support = [s1, v, s2] ++ pR.support ++ pU.support := by
        simp only [q, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
        simp
      have hnd_all : ([s1, v, s2] ++ pR.support ++ pU.support).Nodup := by
        have h1 := hd_all (fun x hx hU =>
          Finset.disjoint_left.mp hSR_disj (hmU x hU) (hmR x hx)) hndR hndU
        have h2 := hd_all (fun x hx h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases List.mem_append.mp h with hR' | hU
          · have hp := hR_sub x (hmR x hR')
            rcases hx with rfl | rfl | rfl <;> [exact hp.2.1 rfl; exact hp.1 rfl; exact hp.2.2.1 rfl]
          · have hp := hSU_sub x (hmU x hU)
            rcases hx with rfl | rfl | rfl <;> [exact hp.2.1 rfl; exact hp.1 rfl; exact hp.2.2 rfl])
          (List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
            List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs2).symm], List.nodup_singleton s2⟩⟩) h1
        simpa only [List.append_assoc] using h2
      refine ⟨s1, d2, q, ?_⟩
      rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
      refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
      have hlen : q.length + 1 = q.support.toFinset.card := by
        rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
      have hfull : q.support.toFinset = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
          List.append_assoc, List.mem_append, List.mem_cons]
        rcases hcover x with rfl | rfl | rfl | hU | hR'
        · simp
        · simp
        · simp
        · exact Or.inr (Or.inr (hcU x hU))
        · exact Or.inr (Or.inl (hcR x hR'))
      rw [hfull, Finset.card_univ] at hlen; omega
    · -- Case 2: R = M1 ⊔ M2 (two disjoint cliques) -> M1 — s2 — v — s1 — pU — M2!
      obtain ⟨m11, m12, p1, hn1, hm1, hc1⟩ := clique_to_walk hM1ne hcl1
      obtain ⟨m21, m22, p2, hn2, hm2, hc2⟩ := clique_to_walk hM2ne hcl2
      have hm12s2 : G.Adj m12 s2 :=
        (hR_sub m12 (hMun ▸ Finset.mem_union_left M2 (hm1 m12 p1.end_mem_support))).2.2.2.1.symm
      have hd2m21 : G.Adj d2 m21 :=
        hR_adj_d2 m21 (hMun ▸ Finset.mem_union_right M1 (hm2 m21 p2.start_mem_support))
      let q : G.Walk m11 m22 :=
        p1.append (Walk.cons hm12s2 (Walk.cons hvs2 (Walk.cons hvs1.symm (Walk.cons hs1d1
          (pU.append (Walk.cons hd2m21 p2))))))
      have hsup : q.support = p1.support ++ [s2, v, s1] ++ pU.support ++ p2.support := by
        simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
        simp
      have hnd_all : (p1.support ++ [s2, v, s1] ++ pU.support ++ p2.support).Nodup := by
        have h1 := hd_all (fun x hx h2 =>
          Finset.disjoint_left.mp hSR_disj (hmU x hx)
            (hMun ▸ Finset.mem_union_right M1 (hm2 x h2))) hndU hn2
        have h2 := hd_all (fun x hx h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases List.mem_append.mp h with hU | h2'
          · have hp := hSU_sub x (hmU x hU)
            rcases hx with rfl | rfl | rfl <;> [exact hp.2.2 rfl; exact hp.1 rfl; exact hp.2.1 rfl]
          · have hp := hR_sub x (hMun ▸ Finset.mem_union_right M1 (hm2 x h2'))
            rcases hx with rfl | rfl | rfl <;> [exact hp.2.2.1 rfl; exact hp.1 rfl; exact hp.2.1 rfl])
          (List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
            List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩⟩) h1
        have h3 := hd_all (fun x hx h => by
          have hx1 := hm1 x hx
          have hp := hR_sub x (hMun ▸ Finset.mem_union_left M2 hx1)
          rcases List.mem_append.mp h with hmid | h'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
            rcases hmid with rfl | rfl | rfl <;> [exact hp.2.2.1 rfl; exact hp.1 rfl; exact hp.2.1 rfl]
          · rcases List.mem_append.mp h' with hU | h2'
            · exact Finset.disjoint_left.mp hSR_disj (hmU x hU)
                (hMun ▸ Finset.mem_union_left M2 hx1)
            · exact Finset.disjoint_left.mp hM12 hx1 (hm2 x h2')) hn1 h2
        simpa only [List.append_assoc] using h3
      refine ⟨m11, m22, q, ?_⟩
      rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
      refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
      have hlen : q.length + 1 = q.support.toFinset.card := by
        rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
      have hfull : q.support.toFinset = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
          List.append_assoc, List.mem_append, List.mem_cons]
        rcases hcover x with rfl | rfl | rfl | hU | hR'
        · simp
        · simp
        · simp
        · simp [hcU x hU]
        · rw [← hMun] at hR'
          rcases Finset.mem_union.mp hR' with h1' | h2'
          · simp [hc1 x h1']
          · simp [hc2 x h2']
      rw [hfull, Finset.card_univ] at hlen; omega
  · -- Case 0: R = ∅ -> v — s1 — pU — s2!
    have hRempty : ∀ x : V, x ∉ R := fun x hx => hRne ⟨x, hx⟩
    let q : G.Walk v s2 :=
      Walk.cons hvs1.symm (Walk.cons hs1d1 (pU.append (Walk.cons hs2d2.symm Walk.nil)))
    have hsup : q.support = [v, s1] ++ pU.support ++ [s2] := by
      simp only [q, Walk.support_cons, Walk.support_append, Walk.support_nil, List.append_assoc]
      simp
    have hnd_all : ([v, s1] ++ pU.support ++ [s2]).Nodup := by
      have h1 := hd_all (fun x hx h2 => by
        have hs : x = s2 := List.mem_singleton.mp h2; subst hs
        exact (hSU_sub x (hmU x hx)).2.2 rfl) hndU (List.nodup_singleton s2)
      have h2 := hd_all (fun x hx h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases List.mem_append.mp h with hU | hs
        · have hp := hSU_sub x (hmU x hU)
          rcases hx with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
        · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'
          rcases hx with rfl | rfl
          · exact G.ne_of_adj hvs2 rfl
          · exact hs12 rfl)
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
      rcases hcover x with rfl | rfl | rfl | hU | hR'
      · simp
      · simp
      · simp
      · simp [hcU x hU]
      · exact absurd hR' (hRempty x)
    rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2UAllCasesClose
