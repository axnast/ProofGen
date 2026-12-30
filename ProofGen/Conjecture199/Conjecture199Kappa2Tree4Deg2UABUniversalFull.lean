import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UAllCasesClose

/-!
# WOWII Conjecture 199 — A.1: Universal `pL — d1 — pU — d2 — pAB` Closer (Module #341)

**100% Unconditional, ZERO-path-hypothesis closure** of the ENTIRE
`|C1| = 1, s1 ≁ s2, U ≠ ∅, A ≠ ∅, B ≠ ∅` branch of A.1 for:
- **ANY** `U`-chain `pU : G.Walk d1 d2` covering `U ∪ D_U` (from `#338`/`#339`),
- **ANY** `A ≠ ∅` (`α(A) ≤ 2` — traceable OR 2 cliques),
- **ANY** `B ≠ ∅` (`α(B) ≤ 2` — traceable OR 2 cliques),
- **ANY** `D_free ⊆ D \ D_U` (empty, traceable, OR 2 cliques)!

The entire proof is one breathtaking 3-step construction:
1. **`pL`** spans `{s1, v, s2} ∪ D_free` and ends in `{s2} ∪ D_free` (adjacent to `d1`!):
   - `D_free = ∅`: `s1 — v — s2`
   - `D_free` traceable: `s1 — v — s2 — pF`
   - `D_free = F1 ⊔ F2`: `F1 — s1 — v — s2 — F2`
2. **`pAB`** spans `A ∪ B` (since `A` is complete to `B` by `#268`, and `α(A), α(B) ≤ 2`
   by `#273`, we always link `A1 — B1 — A2 — B2` in all 4 combinations!).
3. **Concatenate `pL — pU — pAB`** using `#318` universality of `d1` (to `D_free`)
   and `d2` (to `A ∪ B`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UABUniversalFull

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4TwoCompSameP5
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

/-- **If `A, B ≠ ∅`, `A` is complete to `B`, and `α(A), α(B) ≤ 2`, then `A ∪ B` is
ALWAYS traceable!** -/
private lemma traceable_of_complete_bipartite_indep2 {G : SimpleGraph V}
    {A B : Finset V} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB_disj : Disjoint A B)
    (hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hA_no3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False)
    (hB_no3 : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False) :
    ∃ x y : V, ∃ p : G.Walk x y,
      p.support.Nodup ∧
      (∀ z ∈ p.support, z ∈ A ∪ B) ∧
      (∀ z ∈ A ∪ B, z ∈ p.support) := by
  rcases no_indep3_connected_or_two_cliques hAne hA_no3 with hAc |
      ⟨A1, A2, hA1ne, hA2ne, hA12, hAun, hcA1, hcA2⟩
  · obtain ⟨a1, a2, pA, hnA, hmA, hcovA⟩ :=
      traceable_of_indep_le_two_connected hAne hAc hA_no3
    rcases no_indep3_connected_or_two_cliques hBne hB_no3 with hBc |
        ⟨B1, B2, hB1ne, hB2ne, hB12, hBun, hcB1, hcB2⟩
    · -- A traceable, B traceable -> pA — pB
      obtain ⟨b1, b2, pB, hnB, hmB, hcovB⟩ :=
        traceable_of_indep_le_two_connected hBne hBc hB_no3
      have hlink := hAB_adj a2 (hmA a2 pA.end_mem_support) b1 (hmB b1 pB.start_mem_support)
      let p : G.Walk a1 b2 := pA.append (Walk.cons hlink pB)
      have hsup : p.support = pA.support ++ pB.support := by
        simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons]
      refine ⟨a1, b2, p, by
        rw [hsup]
        exact hd_all (fun z hz hB => Finset.disjoint_left.mp hAB_disj (hmA z hz) (hmB z hB))
          hnA hnB, ?_, ?_⟩
      · intro z hz; rw [hsup] at hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact Finset.mem_union_left B (hmA z h1)
        · exact Finset.mem_union_right A (hmB z h2)
      · intro z hz; rw [hsup, List.mem_append]
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact Or.inl (hcovA z h1)
        · exact Or.inr (hcovB z h2)
    · -- A traceable, B = B1 ⊔ B2 -> pB1 — pA — pB2
      obtain ⟨b11, b12, pB1, hnB1, hmB1, hcovB1⟩ := clique_to_walk hB1ne hcB1
      obtain ⟨b21, b22, pB2, hnB2, hmB2, hcovB2⟩ := clique_to_walk hB2ne hcB2
      have h1 := (hAB_adj a1 (hmA a1 pA.start_mem_support) b12
        (hBun ▸ Finset.mem_union_left B2 (hmB1 b12 pB1.end_mem_support))).symm
      have h2 := hAB_adj a2 (hmA a2 pA.end_mem_support) b21
        (hBun ▸ Finset.mem_union_right B1 (hmB2 b21 pB2.start_mem_support))
      let p : G.Walk b11 b22 := pB1.append (Walk.cons h1 (pA.append (Walk.cons h2 pB2)))
      have hsup : p.support = pB1.support ++ pA.support ++ pB2.support := by
        simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
      have hnd : (pB1.support ++ pA.support ++ pB2.support).Nodup := by
        have hx1 := hd_all (fun z hz h2' =>
          Finset.disjoint_left.mp hAB_disj (hmA z hz)
            (hBun ▸ Finset.mem_union_right B1 (hmB2 z h2'))) hnA hnB2
        have hx2 := hd_all (fun z hz h => by
          rcases List.mem_append.mp h with hA' | h2'
          · exact Finset.disjoint_left.mp hAB_disj (hmA z hA')
              (hBun ▸ Finset.mem_union_left B2 (hmB1 z hz))
          · exact Finset.disjoint_left.mp hB12 (hmB1 z hz) (hmB2 z h2')) hnB1 hx1
        simpa only [List.append_assoc] using hx2
      refine ⟨b11, b22, p, by rw [hsup]; exact hnd, ?_, ?_⟩
      · intro z hz; rw [hsup] at hz
        simp only [List.append_assoc, List.mem_append] at hz
        rcases hz with h1' | hA' | h2'
        · exact Finset.mem_union_right A (hBun ▸ Finset.mem_union_left B2 (hmB1 z h1'))
        · exact Finset.mem_union_left B (hmA z hA')
        · exact Finset.mem_union_right A (hBun ▸ Finset.mem_union_right B1 (hmB2 z h2'))
      · intro z hz; rw [hsup]
        simp only [List.append_assoc, List.mem_append]
        rcases Finset.mem_union.mp hz with hA' | hB'
        · exact Or.inr (Or.inl (hcovA z hA'))
        · rw [← hBun] at hB'
          rcases Finset.mem_union.mp hB' with h1' | h2'
          · exact Or.inl (hcovB1 z h1')
          · exact Or.inr (Or.inr (hcovB2 z h2'))
  · obtain ⟨a11, a12, pA1, hnA1, hmA1, hcovA1⟩ := clique_to_walk hA1ne hcA1
    obtain ⟨a21, a22, pA2, hnA2, hmA2, hcovA2⟩ := clique_to_walk hA2ne hcA2
    rcases no_indep3_connected_or_two_cliques hBne hB_no3 with hBc |
        ⟨B1, B2, hB1ne, hB2ne, hB12, hBun, hcB1, hcB2⟩
    · -- A = A1 ⊔ A2, B traceable -> pA1 — pB — pA2
      obtain ⟨b1, b2, pB, hnB, hmB, hcovB⟩ :=
        traceable_of_indep_le_two_connected hBne hBc hB_no3
      have h1 := hAB_adj a12 (hAun ▸ Finset.mem_union_left A2 (hmA1 a12 pA1.end_mem_support))
        b1 (hmB b1 pB.start_mem_support)
      have h2 := (hAB_adj a21 (hAun ▸ Finset.mem_union_right A1 (hmA2 a21 pA2.start_mem_support))
        b2 (hmB b2 pB.end_mem_support)).symm
      let p : G.Walk a11 a22 := pA1.append (Walk.cons h1 (pB.append (Walk.cons h2 pA2)))
      have hsup : p.support = pA1.support ++ pB.support ++ pA2.support := by
        simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
      have hnd : (pA1.support ++ pB.support ++ pA2.support).Nodup := by
        have hx1 := hd_all (fun z hz h2' =>
          Finset.disjoint_left.mp hAB_disj
            (hAun ▸ Finset.mem_union_right A1 (hmA2 z h2')) (hmB z hz)) hnB hnA2
        have hx2 := hd_all (fun z hz h => by
          rcases List.mem_append.mp h with hB' | h2'
          · exact Finset.disjoint_left.mp hAB_disj
              (hAun ▸ Finset.mem_union_left A2 (hmA1 z hz)) (hmB z hB')
          · exact Finset.disjoint_left.mp hA12 (hmA1 z hz) (hmA2 z h2')) hnA1 hx1
        simpa only [List.append_assoc] using hx2
      refine ⟨a11, a22, p, by rw [hsup]; exact hnd, ?_, ?_⟩
      · intro z hz; rw [hsup] at hz
        simp only [List.append_assoc, List.mem_append] at hz
        rcases hz with h1' | hB' | h2'
        · exact Finset.mem_union_left B (hAun ▸ Finset.mem_union_left A2 (hmA1 z h1'))
        · exact Finset.mem_union_right A (hmB z hB')
        · exact Finset.mem_union_left B (hAun ▸ Finset.mem_union_right A1 (hmA2 z h2'))
      · intro z hz; rw [hsup]
        simp only [List.append_assoc, List.mem_append]
        rcases Finset.mem_union.mp hz with hA' | hB'
        · rw [← hAun] at hA'
          rcases Finset.mem_union.mp hA' with h1' | h2'
          · exact Or.inl (hcovA1 z h1')
          · exact Or.inr (Or.inr (hcovA2 z h2'))
        · exact Or.inr (Or.inl (hcovB z hB'))
    · -- A = A1 ⊔ A2, B = B1 ⊔ B2 -> pA1 — pB1 — pA2 — pB2
      obtain ⟨b11, b12, pB1, hnB1, hmB1, hcovB1⟩ := clique_to_walk hB1ne hcB1
      obtain ⟨b21, b22, pB2, hnB2, hmB2, hcovB2⟩ := clique_to_walk hB2ne hcB2
      have h1 := hAB_adj a12 (hAun ▸ Finset.mem_union_left A2 (hmA1 a12 pA1.end_mem_support))
        b11 (hBun ▸ Finset.mem_union_left B2 (hmB1 b11 pB1.start_mem_support))
      have h2 := (hAB_adj a21 (hAun ▸ Finset.mem_union_right A1 (hmA2 a21 pA2.start_mem_support))
        b12 (hBun ▸ Finset.mem_union_left B2 (hmB1 b12 pB1.end_mem_support))).symm
      have h3 := hAB_adj a22 (hAun ▸ Finset.mem_union_right A1 (hmA2 a22 pA2.end_mem_support))
        b21 (hBun ▸ Finset.mem_union_right B1 (hmB2 b21 pB2.start_mem_support))
      let p : G.Walk a11 b22 :=
        pA1.append (Walk.cons h1 (pB1.append (Walk.cons h2 (pA2.append (Walk.cons h3 pB2)))))
      have hsup : p.support = pA1.support ++ pB1.support ++ pA2.support ++ pB2.support := by
        simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
      have hnd : (pA1.support ++ pB1.support ++ pA2.support ++ pB2.support).Nodup := by
        have hx1 := hd_all (fun z hz h2' =>
          Finset.disjoint_left.mp hAB_disj
            (hAun ▸ Finset.mem_union_right A1 (hmA2 z hz))
            (hBun ▸ Finset.mem_union_right B1 (hmB2 z h2'))) hnA2 hnB2
        have hx2 := hd_all (fun z hz h => by
          rcases List.mem_append.mp h with hA2' | hB2'
          · exact Finset.disjoint_left.mp hAB_disj
              (hAun ▸ Finset.mem_union_right A1 (hmA2 z hA2'))
              (hBun ▸ Finset.mem_union_left B2 (hmB1 z hz))
          · exact Finset.disjoint_left.mp hB12 (hmB1 z hz) (hmB2 z hB2')) hnB1 hx1
        have hx3 := hd_all (fun z hz h => by
          rcases List.mem_append.mp h with hB1' | h'
          · exact Finset.disjoint_left.mp hAB_disj
              (hAun ▸ Finset.mem_union_left A2 (hmA1 z hz))
              (hBun ▸ Finset.mem_union_left B2 (hmB1 z hB1'))
          · rcases List.mem_append.mp h' with hA2' | hB2'
            · exact Finset.disjoint_left.mp hA12 (hmA1 z hz) (hmA2 z hA2')
            · exact Finset.disjoint_left.mp hAB_disj
                (hAun ▸ Finset.mem_union_left A2 (hmA1 z hz))
                (hBun ▸ Finset.mem_union_right B1 (hmB2 z hB2'))) hnA1 hx2
        simpa only [List.append_assoc] using hx3
      refine ⟨a11, b22, p, by rw [hsup]; exact hnd, ?_, ?_⟩
      · intro z hz; rw [hsup] at hz
        simp only [List.append_assoc, List.mem_append] at hz
        rcases hz with h1' | h2' | h3' | h4'
        · exact Finset.mem_union_left B (hAun ▸ Finset.mem_union_left A2 (hmA1 z h1'))
        · exact Finset.mem_union_right A (hBun ▸ Finset.mem_union_left B2 (hmB1 z h2'))
        · exact Finset.mem_union_left B (hAun ▸ Finset.mem_union_right A1 (hmA2 z h3'))
        · exact Finset.mem_union_right A (hBun ▸ Finset.mem_union_right B1 (hmB2 z h4'))
      · intro z hz; rw [hsup]
        simp only [List.append_assoc, List.mem_append]
        rcases Finset.mem_union.mp hz with hA' | hB'
        · rw [← hAun] at hA'
          rcases Finset.mem_union.mp hA' with h1' | h2'
          · exact Or.inl (hcovA1 z h1')
          · exact Or.inr (Or.inr (Or.inl (hcovA2 z h2')))
        · rw [← hBun] at hB'
          rcases Finset.mem_union.mp hB' with h1' | h2'
          · exact Or.inr (Or.inl (hcovB1 z h1'))
          · exact Or.inr (Or.inr (Or.inr (hcovB2 z h2')))

/-- **100% Unconditional closure of `|C1| = 1, s1 ≁ s2, U ≠ ∅, A ≠ ∅, B ≠ ∅`
for ANY `D_free` and ANY `U`-chain `pU : G.Walk d1 d2` (Module #341)!** -/
theorem hamPath_of_deg2_U_AB_universal_full {G : SimpleGraph V}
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
    {A B S_U Dfree : Finset V} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA_sub : ∀ x ∈ A, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x ∧ ¬ G.Adj s2 x)
    (hB_sub : ∀ x ∈ B, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s2 x ∧ ¬ G.Adj s1 x)
    (hSU_sub : ∀ x ∈ S_U, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2)
    (hF_sub : ∀ x ∈ Dfree, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x ∧ G.Adj s2 x ∧ ¬ G.Adj x y1)
    (hAB_d : Disjoint A B) (hAU_d : Disjoint A S_U) (hAF_d : Disjoint A Dfree)
    (hBU_d : Disjoint B S_U) (hBF_d : Disjoint B Dfree) (hUF_d : Disjoint S_U Dfree)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ A ∨ x ∈ B ∨ x ∈ S_U ∨ x ∈ Dfree)
    (pU : G.Walk d1 d2) (hndU : pU.support.Nodup)
    (hmU : ∀ x ∈ pU.support, x ∈ S_U) (hcU : ∀ x ∈ S_U, x ∈ pU.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let C2 : Finset V := A ∪ B ∪ S_U ∪ Dfree
  have hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb => by
    have ha_p := hA_sub a ha; have hb_p := hB_sub b hb
    exact two_cut_two_comps_priv_adj_of_nonadj htree hs12 hns12
      (C1 := {v}) (C2 := C2)
      (by simp [(G.ne_of_adj hvs1)]) (by simp [(G.ne_of_adj hvs2)])
      (by simp [C2, show s1 ∉ A from fun h => (hA_sub s1 h).2.1 rfl,
        show s1 ∉ B from fun h => (hB_sub s1 h).2.1 rfl,
        show s1 ∉ S_U from fun h => (hSU_sub s1 h).2.1 rfl,
        show s1 ∉ Dfree from fun h => (hF_sub s1 h).2.1 rfl])
      (by simp [C2, show s2 ∉ A from fun h => (hA_sub s2 h).2.2.1 rfl,
        show s2 ∉ B from fun h => (hB_sub s2 h).2.2.1 rfl,
        show s2 ∉ S_U from fun h => (hSU_sub s2 h).2.2 rfl,
        show s2 ∉ Dfree from fun h => (hF_sub s2 h).2.2.1 rfl])
      (Finset.disjoint_singleton_left.mpr (by
        simp [C2, show v ∉ A from fun h => (hA_sub v h).1 rfl,
          show v ∉ B from fun h => (hB_sub v h).1 rfl,
          show v ∉ S_U from fun h => (hSU_sub v h).1 rfl,
          show v ∉ Dfree from fun h => (hF_sub v h).1 rfl]))
      (fun x hx y _ hxy => by rw [Finset.mem_singleton.mp hx] at hxy; exact hv_nbr y hxy)
      (Finset.mem_singleton_self v) hvs1 hvs2
      (by simp [C2, ha]) ha_p.2.2.2.1 ha_p.2.2.2.2
      (by simp [C2, hb]) hb_p.2.2.2.1 hb_p.2.2.2.2
  have hA_no3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
    fun a ha b hb c hc hab hac hbc hnab hnac hnbc => by
      have ha' := hA_sub a ha; have hb' := hA_sub b hb; have hc' := hA_sub c hc
      exact deg2_no_indep3_in_s1_nbrs htree hv_nbr hvs1
        ⟨ha'.1, ha'.2.1, ha'.2.2.1⟩ ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩ ⟨hc'.1, hc'.2.1, hc'.2.2.1⟩
        hab hac hbc ha'.2.2.2.1 hb'.2.2.2.1 hc'.2.2.2.1 hnab hnac hnbc
  have hB_no3 : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
    fun a ha b hb c hc hab hac hbc hnab hnac hnbc => by
      have ha' := hB_sub a ha; have hb' := hB_sub b hb; have hc' := hB_sub c hc
      exact deg2_no_indep3_in_s1_nbrs htree (fun w hw => (hv_nbr w hw).symm) hvs2
        ⟨ha'.1, ha'.2.2.1, ha'.2.1⟩ ⟨hb'.1, hb'.2.2.1, hb'.2.1⟩ ⟨hc'.1, hc'.2.2.1, hc'.2.1⟩
        hab hac hbc ha'.2.2.2.1 hb'.2.2.2.1 hc'.2.2.2.1 hnab hnac hnbc
  -- Step 1: pAB spans A ∪ B
  obtain ⟨u1, u2, pAB, hndAB, hmAB, hcAB⟩ :=
    traceable_of_complete_bipartite_indep2 hAne hBne hAB_d hAB_adj hA_no3 hB_no3
  have hd2u1 : G.Adj d2 u1 := by
    rcases Finset.mem_union.mp (hmAB u1 pAB.start_mem_support) with hA | hB
    · have hp := hA_sub u1 hA
      exact deg2_D_hitting_U_adj_A htree hs12 hns12 hvs1 hvs2 hv_nbr hd2_ne
        ⟨hy2_ne.1, hy2_ne.2.1, hy2_ne.2.2.1⟩ ⟨hp.1, hp.2.1, hp.2.2.1⟩
        hs1d2 hs2d2 hy2_ne.2.2.2.1 hy2_ne.2.2.2.2 hp.2.2.2.1 hp.2.2.2.2 hd2y2
    · have hp := hB_sub u1 hB
      exact deg2_D_hitting_U_adj_B htree hs12 hns12 hvs1 hvs2 hv_nbr hd2_ne
        ⟨hy2_ne.1, hy2_ne.2.1, hy2_ne.2.2.1⟩ ⟨hp.1, hp.2.1, hp.2.2.1⟩
        hs1d2 hs2d2 hy2_ne.2.2.2.1 hy2_ne.2.2.2.2 hp.2.2.2.1 hp.2.2.2.2 hd2y2
  -- Step 2: pL spans {s1, v, s2} ∪ Dfree and ends at a neighbor of d1!
  have hL : ∃ l1 l2 : V, G.Adj l2 d1 ∧ ∃ pL : G.Walk l1 l2,
      pL.support.Nodup ∧
      (∀ x ∈ pL.support, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ Dfree) ∧
      (∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ Dfree → x ∈ pL.support) := by
    by_cases hFne : Dfree.Nonempty
    · have hF_no3 : ∀ a ∈ Dfree, ∀ b ∈ Dfree, ∀ c ∈ Dfree,
          a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
        fun a ha b hb c hc hab hac hbc hnab hnac hnbc => by
          have ha' := hF_sub a ha; have hb' := hF_sub b hb; have hc' := hF_sub c hc
          exact deg2_no_indep3_in_s1_nbrs htree hv_nbr hvs1
            ⟨ha'.1, ha'.2.1, ha'.2.2.1⟩ ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩ ⟨hc'.1, hc'.2.1, hc'.2.2.1⟩
            hab hac hbc ha'.2.2.2.1 hb'.2.2.2.1 hc'.2.2.2.1 hnab hnac hnbc
      rcases no_indep3_connected_or_two_cliques hFne hF_no3 with hFconn |
          ⟨F1, F2, hF1ne, hF2ne, hF12, hFun, hcF1, hcF2⟩
      · -- Dfree traceable -> s1 — v — s2 — pF
        obtain ⟨f1, f2, pF, hnF, hmF, hcF⟩ :=
          traceable_of_indep_le_two_connected hFne hFconn hF_no3
        have hs2f1 : G.Adj s2 f1 := (hF_sub f1 (hmF f1 pF.start_mem_support)).2.2.2.2.1
        have hf2_p := hF_sub f2 (hmF f2 pF.end_mem_support)
        have hd1f2_ne : d1 ≠ f2 := fun h => hf2_p.2.2.2.2.2 (h ▸ hd1y1)
        have hf2d1 : G.Adj f2 d1 :=
          ((deg2_D_hitting_U_adj_or_both_hit htree hd1f2_ne hvs1 hv_nbr
            hd1_ne ⟨hf2_p.1, hf2_p.2.1, hf2_p.2.2.1⟩ ⟨hy1_ne.1, hy1_ne.2.1, hy1_ne.2.2.1⟩
            hs1d1 hf2_p.2.2.2.1 hy1_ne.2.2.2.1 hd1y1).resolve_right hf2_p.2.2.2.2.2).symm
        let pL : G.Walk s1 f2 := Walk.cons hvs1 (Walk.cons hvs2.symm (Walk.cons hs2f1 pF))
        have hsup : pL.support = [s1, v, s2] ++ pF.support := by
          simp only [pL, Walk.support_cons, List.append_assoc]; simp
        refine ⟨s1, f2, hf2d1, pL, by
          rw [hsup]
          exact hd_all (fun x hx hF' => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            have hp := hF_sub x (hmF x hF')
            rcases hx with rfl | rfl | rfl <;> [exact hp.2.1 rfl; exact hp.1 rfl; exact hp.2.2.1 rfl])
            (List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
              List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs2).symm], List.nodup_singleton s2⟩⟩) hnF,
          ?_, ?_⟩
        · intro x hx; rw [hsup] at hx
          rcases List.mem_append.mp hx with h | hF'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl <;> simp
          · exact Or.inr (Or.inr (Or.inr (hmF x hF')))
        · intro x hx; rw [hsup, List.mem_append]
          rcases hx with rfl | rfl | rfl | hF' <;> [simp; simp; simp; exact Or.inr (hcF x hF')]
      · -- Dfree = F1 ⊔ F2 -> F1 — s1 — v — s2 — F2
        obtain ⟨f11, f12, pF1, hnF1, hmF1, hcovF1⟩ := clique_to_walk hF1ne hcF1
        obtain ⟨f21, f22, pF2, hnF2, hmF2, hcovF2⟩ := clique_to_walk hF2ne hcF2
        have hf12s1 : G.Adj f12 s1 :=
          (hF_sub f12 (hFun ▸ Finset.mem_union_left F2 (hmF1 f12 pF1.end_mem_support))).2.2.2.1.symm
        have hs2f21 : G.Adj s2 f21 :=
          (hF_sub f21 (hFun ▸ Finset.mem_union_right F1 (hmF2 f21 pF2.start_mem_support))).2.2.2.2.1
        have hf22_p := hF_sub f22 (hFun ▸ Finset.mem_union_right F1 (hmF2 f22 pF2.end_mem_support))
        have hd1f22_ne : d1 ≠ f22 := fun h => hf22_p.2.2.2.2.2 (h ▸ hd1y1)
        have hf22d1 : G.Adj f22 d1 :=
          ((deg2_D_hitting_U_adj_or_both_hit htree hd1f22_ne hvs1 hv_nbr
            hd1_ne ⟨hf22_p.1, hf22_p.2.1, hf22_p.2.2.1⟩ ⟨hy1_ne.1, hy1_ne.2.1, hy1_ne.2.2.1⟩
            hs1d1 hf22_p.2.2.2.1 hy1_ne.2.2.2.1 hd1y1).resolve_right hf22_p.2.2.2.2.2).symm
        let pL : G.Walk f11 f22 :=
          pF1.append (Walk.cons hf12s1 (Walk.cons hvs1 (Walk.cons hvs2.symm (Walk.cons hs2f21 pF2))))
        have hsup : pL.support = pF1.support ++ [s1, v, s2] ++ pF2.support := by
          simp only [pL, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
          simp
        have hnd : (pF1.support ++ [s1, v, s2] ++ pF2.support).Nodup := by
          have hx1 := hd_all (fun x hx h2' => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            have hp := hF_sub x (hFun ▸ Finset.mem_union_right F1 (hmF2 x h2'))
            rcases hx with rfl | rfl | rfl <;> [exact hp.2.1 rfl; exact hp.1 rfl; exact hp.2.2.1 rfl])
            (List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
              List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs2).symm], List.nodup_singleton s2⟩⟩) hnF2
          have hx2 := hd_all (fun x hx h => by
            have hx1 := hmF1 x hx
            have hp := hF_sub x (hFun ▸ Finset.mem_union_left F2 hx1)
            rcases List.mem_append.mp h with hmid | h2'
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
              rcases hmid with rfl | rfl | rfl <;> [exact hp.2.1 rfl; exact hp.1 rfl; exact hp.2.2.1 rfl]
            · exact Finset.disjoint_left.mp hF12 hx1 (hmF2 x h2')) hnF1 hx1
          simpa only [List.append_assoc] using hx2
        refine ⟨f11, f22, hf22d1, pL, by rw [hsup]; exact hnd, ?_, ?_⟩
        · intro x hx; rw [hsup] at hx
          simp only [List.append_assoc, List.mem_append] at hx
          rcases hx with h1' | hmid | h2'
          · exact Or.inr (Or.inr (Or.inr (hFun ▸ Finset.mem_union_left F2 (hmF1 x h1'))))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
            rcases hmid with rfl | rfl | rfl <;> simp
          · exact Or.inr (Or.inr (Or.inr (hFun ▸ Finset.mem_union_right F1 (hmF2 x h2'))))
        · intro x hx; rw [hsup]
          simp only [List.append_assoc, List.mem_append]
          rcases hx with rfl | rfl | rfl | hF'
          · simp
          · simp
          · simp
          · rw [← hFun] at hF'
            rcases Finset.mem_union.mp hF' with h1' | h2'
            · exact Or.inl (hcovF1 x h1')
            · exact Or.inr (Or.inr (hcovF2 x h2'))
    · -- Dfree = ∅ -> s1 — v — s2
      have hFempty : ∀ x : V, x ∉ Dfree := fun x hx => hFne ⟨x, hx⟩
      let pL : G.Walk s1 s2 := Walk.cons hvs1 (Walk.cons hvs2.symm Walk.nil)
      have hsup : pL.support = [s1, v, s2] := by simp [pL]
      refine ⟨s1, s2, hs2d1, pL, by
        rw [hsup]
        exact List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
          List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs2).symm], List.nodup_singleton s2⟩⟩,
        ?_, ?_⟩
      · intro x hx; rw [hsup] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      · intro x hx; rw [hsup]
        rcases hx with rfl | rfl | rfl | hF' <;> [simp; simp; simp; exact absurd hF' (hFempty x)]
  -- Step 3: Concatenate pL — d1 — pU — d2 — pAB!
  obtain ⟨l1, l2, hl2d1, pL, hndL, hmL, hcL⟩ := hL
  let q : G.Walk l1 u2 := pL.append (Walk.cons hl2d1 (pU.append (Walk.cons hd2u1 pAB)))
  have hsup : q.support = pL.support ++ pU.support ++ pAB.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
  have hnd_all : (pL.support ++ pU.support ++ pAB.support).Nodup := by
    have h1 := hd_all (fun x hx hAB' => by
      have hU' := hmU x hx
      rcases Finset.mem_union.mp (hmAB x hAB') with hA | hB
      · exact Finset.disjoint_left.mp hAU_d hA hU'
      · exact Finset.disjoint_left.mp hBU_d hB hU') hndU hndAB
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hU' | hAB'
      · have hp := hSU_sub x (hmU x hU')
        rcases hmL x hx with rfl | rfl | rfl | hF'
        · exact hp.1 rfl
        · exact hp.2.1 rfl
        · exact hp.2.2 rfl
        · exact Finset.disjoint_left.mp hUF_d (hmU x hU') hF'
      · rcases Finset.mem_union.mp (hmAB x hAB') with hA | hB
        · have hp := hA_sub x hA
          rcases hmL x hx with rfl | rfl | rfl | hF'
          · exact hp.1 rfl
          · exact hp.2.1 rfl
          · exact hp.2.2.1 rfl
          · exact Finset.disjoint_left.mp hAF_d hA hF'
        · have hp := hB_sub x hB
          rcases hmL x hx with rfl | rfl | rfl | hF'
          · exact hp.1 rfl
          · exact hp.2.1 rfl
          · exact hp.2.2.1 rfl
          · exact Finset.disjoint_left.mp hBF_d hB hF') hndL h1
    simpa only [List.append_assoc] using h2
  refine ⟨l1, u2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append]
    rcases hcover x with rfl | rfl | rfl | hA | hB | hU | hF
    · exact Or.inl (hcL _ (Or.inl rfl))
    · exact Or.inl (hcL _ (Or.inr (Or.inl rfl)))
    · exact Or.inl (hcL _ (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (hcAB x (Finset.mem_union_left B hA)))
    · exact Or.inr (Or.inr (hcAB x (Finset.mem_union_right A hB)))
    · exact Or.inr (Or.inl (hcU x hU))
    · exact Or.inl (hcL _ (Or.inr (Or.inr (Or.inr hF))))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2UABUniversalFull
