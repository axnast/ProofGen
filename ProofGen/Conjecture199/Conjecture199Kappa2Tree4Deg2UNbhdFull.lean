import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UAutoDecomp

/-!
# WOWII Conjecture 199 — A.1: Complete `N_D(K) ∪ K` Spanning Path (Module #339)

**Nuclear closure for ANY `U`-component `K` with arbitrarily large `D`-neighborhood `M = N_D(K)` (`|M| ≥ 2`)**:

For `|C1| = 1, s1 ≁ s2` under `TreeLe G 4`:
- Every `d ∈ M` dominates ALL of `K` (by `#317` `deg2_U_component_dominated_by_D`).
- `α(G[M]) ≤ 2` (by `#273` `deg2_no_indep3_in_s1_nbrs`, since `M ⊆ N(s1)`).
- By `#273` `no_indep3_connected_or_two_cliques`, either:
  1. `G[M]` is connected → traceable path `d1 — d2 — rest` (`|M| ≥ 2`) → splice `pK`
     between `d1` and `d2` to get **`d1 — pK — d2 — rest`**!
  2. `M = M1 ⊔ M2` (two disjoint nonempty cliques) → **`M1 — pK — M2`**!

In **BOTH** cases, **`M ∪ K` ALWAYS has a spanning simple path `p : G.Walk dStart dEnd`
with BOTH endpoints `dStart, dEnd ∈ M`!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UNbhdFull

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoD
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAndU
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoCutU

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

/-- **Unconditional spanning simple path of `M ∪ K` with BOTH endpoints in `M` (Module #339)!**
Works for ANY `U`-component `K` and ANY `M ⊆ D` (`|M| ≥ 2`) where every `d ∈ M` hits `K`. -/
theorem deg2_U_block_hamPath {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    {M K : Finset V}
    (hM_card : 2 ≤ M.card)
    (hKne : K.Nonempty)
    (hMK_disj : Disjoint M K)
    (hM_sub : ∀ d ∈ M, d ≠ v ∧ d ≠ s1 ∧ d ≠ s2 ∧ G.Adj s1 d)
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x)
    (hK_conn : (G.induce (K : Set V)).Connected)
    (hM_hits : ∀ d ∈ M, ∃ y ∈ K, G.Adj d y) :
    ∃ d1 d2 : V, d1 ∈ M ∧ d2 ∈ M ∧ ∃ p : G.Walk d1 d2,
      p.support.Nodup ∧
      (∀ x ∈ p.support, x ∈ M ∨ x ∈ K) ∧
      (∀ x : V, x ∈ M ∨ x ∈ K → x ∈ p.support) := by
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨d0, hd0M⟩ := hMne
  obtain ⟨y0, hy0K, hd0y0⟩ := hM_hits d0 hd0M
  have hd0_p := hM_sub d0 hd0M
  obtain ⟨u1, u2, pK, hndK, hmK, hcK⟩ :=
    deg2_U_component_traceable htree hv_nbr hs1v ⟨hd0_p.1, hd0_p.2.1, hd0_p.2.2.1⟩
      hd0_p.2.2.2 hKne hK_sub hK_conn hy0K hd0y0
  have hdom : ∀ d ∈ M, ∀ x ∈ K, G.Adj d x := fun d hd x hx => by
    obtain ⟨y, hyK, hdy⟩ := hM_hits d hd
    have hp := hM_sub d hd
    exact deg2_U_component_dominated_by_D htree hv_nbr hs1v ⟨hp.1, hp.2.1, hp.2.2.1⟩
      hp.2.2.2 hK_sub hK_conn hyK hdy hx
  have hM_no3 : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
    fun a ha b hb c hc hab hac hbc hnab hnac hnbc => by
      have ha' := hM_sub a ha; have hb' := hM_sub b hb; have hc' := hM_sub c hc
      exact deg2_no_indep3_in_s1_nbrs htree hv_nbr hs1v
        ⟨ha'.1, ha'.2.1, ha'.2.2.1⟩ ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩ ⟨hc'.1, hc'.2.1, hc'.2.2.1⟩
        hab hac hbc ha'.2.2.2 hb'.2.2.2 hc'.2.2.2 hnab hnac hnbc
  rcases no_indep3_connected_or_two_cliques hMne hM_no3 with hMconn |
      ⟨M1, M2, hM1ne, hM2ne, hM12, hMun, hcl1, hcl2⟩
  · -- Case 1: G[M] connected -> traceable path pM = d1 — d2 — rest -> splice pK between d1 and d2!
    obtain ⟨a1, a2, pM, hndM, hmM, hcM⟩ :=
      traceable_of_indep_le_two_connected hMne hMconn hM_no3
    cases pM with
    | nil =>
      have : M.card ≤ 1 := by
        calc M.card ≤ (Walk.nil (G := G) (u := a1)).support.toFinset.card :=
              Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hcM x hx))
          _ = 1 := by simp
      omega
    | @cons _ b _ hab pRest =>
      have ha1M : a1 ∈ M := hmM a1 (by simp)
      have hbM : b ∈ M := hmM b (by simp [pRest.start_mem_support])
      have ha2M : a2 ∈ M := hmM a2 (by simp [pRest.end_mem_support])
      have ha1u1 : G.Adj a1 u1 := hdom a1 ha1M u1 (hmK u1 pK.start_mem_support)
      have hu2b : G.Adj u2 b := (hdom b hbM u2 (hmK u2 pK.end_mem_support)).symm
      let p : G.Walk a1 a2 := Walk.cons ha1u1 (pK.append (Walk.cons hu2b pRest))
      have hsup : p.support = [a1] ++ pK.support ++ pRest.support := by
        simp only [p, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
        simp
      have hndR : pRest.support.Nodup := (List.nodup_cons.mp hndM).2
      have ha1_notR : a1 ∉ pRest.support := (List.nodup_cons.mp hndM).1
      have hnd_all : ([a1] ++ pK.support ++ pRest.support).Nodup := by
        have h1 := hd_all (fun x hx hR =>
          Finset.disjoint_left.mp hMK_disj (hmM x (by simp [hR])) (hmK x hx))
          hndK hndR
        have h2 := hd_all (fun x hx h => by
          have hx' : x = a1 := List.mem_singleton.mp hx; subst hx'
          rcases List.mem_append.mp h with hK' | hR
          · exact Finset.disjoint_left.mp hMK_disj ha1M (hmK _ hK')
          · exact ha1_notR hR) (List.nodup_singleton a1) h1
        simpa only [List.append_assoc] using h2
      refine ⟨a1, a2, ha1M, ha2M, p, by rw [hsup]; exact hnd_all, ?_, ?_⟩
      · intro x hx
        rw [hsup] at hx
        simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | hK' | hR
        · exact Or.inl ha1M
        · exact Or.inr (hmK x hK')
        · exact Or.inl (hmM x (by simp [hR]))
      · intro x hx
        rw [hsup]
        simp only [List.append_assoc, List.mem_append, List.mem_singleton]
        rcases hx with hM' | hK'
        · have hxM := hcM x hM'
          simp only [Walk.support_cons, List.mem_cons] at hxM
          rcases hxM with rfl | hR
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hR)
        · exact Or.inr (Or.inl (hcK x hK'))
  · -- Case 2: M = M1 ⊔ M2 (two disjoint nonempty cliques) -> M1 — pK — M2!
    obtain ⟨a11, a12, p1, hn1, hm1, hc1⟩ := clique_to_walk hM1ne hcl1
    obtain ⟨a21, a22, p2, hn2, hm2, hc2⟩ := clique_to_walk hM2ne hcl2
    have ha11M : a11 ∈ M := hMun ▸ Finset.mem_union_left M2 (hm1 a11 p1.start_mem_support)
    have ha12M : a12 ∈ M := hMun ▸ Finset.mem_union_left M2 (hm1 a12 p1.end_mem_support)
    have ha21M : a21 ∈ M := hMun ▸ Finset.mem_union_right M1 (hm2 a21 p2.start_mem_support)
    have ha22M : a22 ∈ M := hMun ▸ Finset.mem_union_right M1 (hm2 a22 p2.end_mem_support)
    have ha12u1 : G.Adj a12 u1 := hdom a12 ha12M u1 (hmK u1 pK.start_mem_support)
    have hu2a21 : G.Adj u2 a21 := (hdom a21 ha21M u2 (hmK u2 pK.end_mem_support)).symm
    let p : G.Walk a11 a22 := p1.append (Walk.cons ha12u1 (pK.append (Walk.cons hu2a21 p2)))
    have hsup : p.support = p1.support ++ pK.support ++ p2.support := by
      simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    have hnd_all : (p1.support ++ pK.support ++ p2.support).Nodup := by
      have h1 := hd_all (fun x hx h2 =>
        Finset.disjoint_left.mp hMK_disj
          (hMun ▸ Finset.mem_union_right M1 (hm2 x h2)) (hmK x hx))
        hndK hn2
      have h2 := hd_all (fun x hx h => by
        have hx1 := hm1 x hx
        rcases List.mem_append.mp h with hK' | h2'
        · exact Finset.disjoint_left.mp hMK_disj
            (hMun ▸ Finset.mem_union_left M2 hx1) (hmK x hK')
        · exact Finset.disjoint_left.mp hM12 hx1 (hm2 x h2'))
        hn1 h1
      simpa only [List.append_assoc] using h2
    refine ⟨a11, a22, ha11M, ha22M, p, by rw [hsup]; exact hnd_all, ?_, ?_⟩
    · intro x hx
      rw [hsup] at hx
      simp only [List.append_assoc, List.mem_append] at hx
      rcases hx with h1' | hK' | h2'
      · exact Or.inl (hMun ▸ Finset.mem_union_left M2 (hm1 x h1'))
      · exact Or.inr (hmK x hK')
      · exact Or.inl (hMun ▸ Finset.mem_union_right M1 (hm2 x h2'))
    · intro x hx
      rw [hsup]
      simp only [List.append_assoc, List.mem_append]
      rcases hx with hM' | hK'
      · rw [← hMun] at hM'
        rcases Finset.mem_union.mp hM' with h1' | h2'
        · exact Or.inl (hc1 x h1')
        · exact Or.inr (Or.inr (hc2 x h2'))
      · exact Or.inr (Or.inl (hcK x hK'))

end ProofGen.Conjecture199.Kappa2Tree4Deg2UNbhdFull
