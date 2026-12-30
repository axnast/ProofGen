import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDom
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomD
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDClose
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDNonClique

/-!
# WOWII Conjecture 199 — A.1: Full `|C1| ≥ 1, Both-Dom C1, U = ∅, D ≠ ∅` Closure (Module #361)

Generalizes ALL remaining `|C1| = 1, U = ∅, D ≠ ∅` subcases (`#329, #336, #344`)
to **ANY `|C1| ≥ 1`** where both `s1` and `s2` dominate `C1`:

1. **`hamPath_both_dom_C1_D_B_empty_conn`**:
   `B = ∅`, `AD` traceable (`pAD`): **`s2 — p1 — s1 — pAD`**!
2. **`hamPath_both_dom_C1_D_B_empty_K1K2`**:
   `B = ∅`, `AD = K1 ⊔ K2`, `d1 ∈ K1 ~ s2`: **`(K1 ending at d1) — s2 — p1 — s1 — K2`**!
3. **`hamPath_both_dom_C1_D_K1K2_K2D_B_trace`**:
   `AD = K1 ⊔ K2`, `K2 ⊆ D`, `B` traceable (`pB`), `a1 ∈ K1 ~ b1`:
   **`p1 — s1 — (K1 ending at a1) — pB — s2 — K2`** (ZERO `B–K2` edges!)
4. **`hamPath_both_dom_C1_D_K1K2_K1D_B_2cliques`**:
   `AD = K1 ⊔ K2`, `B = B1 ⊔ B2`, `d1 ∈ K1 ~ s2`, `a2 ≠ a2' ∈ K2` hitting `B1, B2`:
   **`p1 — s1 — (K1 ending at d1) — s2 — B1 — (K2 from a2 to a2') — B2`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomDAuto

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDNonClique

variable {V : Type*} [Fintype V] [DecidableEq V]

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

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **1. `B = ∅`, `AD` traceable: `s2 — p1 — s1 — pAD` (Module #361).** -/
theorem hamPath_both_dom_C1_D_B_empty_conn {G : SimpleGraph V}
    {s1 s2 u1 u2 w1 w2 : V} (hs12 : s1 ≠ s2)
    {C1 AD : Finset V}
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnAD : s1 ∉ AD ∧ s2 ∉ AD)
    (hdC1AD : Disjoint C1 AD)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ AD)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2C1 : ∀ x ∈ C1, G.Adj s2 x)
    (hs1w1 : G.Adj s1 w1)
    (p1 : G.Walk u1 u2) (pAD : G.Walk w1 w2)
    (hn1 : p1.support.Nodup) (hnAD_nd : pAD.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hmAD : ∀ x ∈ pAD.support, x ∈ AD) (hcAD : ∀ x ∈ AD, x ∈ pAD.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk s2 w2 :=
    Walk.cons (hdom2C1 u1 (hm1 u1 p1.start_mem_support))
      (p1.append (Walk.cons (hdom1C1 u2 (hm1 u2 p1.end_mem_support)).symm
        (Walk.cons hs1w1 pAD)))
  have hsup : q.support = [s2] ++ p1.support ++ [s1] ++ pAD.support := by
    simp only [q, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd : ([s2] ++ p1.support ++ [s1] ++ pAD.support).Nodup := by
    have h1 := hd_all (fun x hx hA => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      exact hnAD.1 (hmAD x hA)) (List.nodup_singleton s1) hnAD_nd
    have h2 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hs1 | hA
      · have hs : x = s1 := List.mem_singleton.mp hs1; subst hs; exact hnC1.1 hx1
      · exact Finset.disjoint_left.mp hdC1AD hx1 (hmAD x hA)) hn1 h1
    have h3 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with h1' | h'
      · exact hnC1.2 (hm1 x h1')
      · rcases List.mem_append.mp h' with hs1 | hA
        · exact hs12.symm (List.mem_singleton.mp hs1)
        · exact hnAD.2 (hmAD x hA)) (List.nodup_singleton s2) h2
    simpa only [List.append_assoc] using h3
  refine ⟨s2, w2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | h1 | hA <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **2. `B = ∅`, `AD = K1 ⊔ K2`, `d1 ∈ K1 ~ s2`: `(K1 ending at d1) — s2 — p1 — s1 — K2` (Module #361).** -/
theorem hamPath_both_dom_C1_D_B_empty_K1K2 {G : SimpleGraph V}
    {s1 s2 u1 u2 d1 : V} (hs12 : s1 ≠ s2)
    {C1 K1 K2 : Finset V} (hK2ne : K2.Nonempty)
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnK1 : s1 ∉ K1 ∧ s2 ∉ K1) (hnK2 : s1 ∉ K2 ∧ s2 ∉ K2)
    (hdC1K1 : Disjoint C1 K1) (hdC1K2 : Disjoint C1 K2) (hdK12 : Disjoint K1 K2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ K1 ∨ x ∈ K2)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2C1 : ∀ x ∈ C1, G.Adj s2 x)
    (hdomK2 : ∀ x ∈ K2, G.Adj s1 x)
    (hcl1 : ∀ x ∈ K1, ∀ y ∈ K1, x ≠ y → G.Adj x y)
    (hcl2 : ∀ x ∈ K2, ∀ y ∈ K2, x ≠ y → G.Adj x y)
    (hd1 : d1 ∈ K1) (hd1s2 : G.Adj d1 s2)
    (p1 : G.Walk u1 u2) (hn1 : p1.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  obtain ⟨k1, pK1, hnK1_nd, hmK1, hcK1⟩ := clique_walk_ending_at hd1 hcl1
  obtain ⟨k21, k22, pK2, hnK2_nd, hmK2, hcK2⟩ := clique_to_walk hK2ne hcl2
  let q : G.Walk k1 k22 :=
    pK1.append (Walk.cons hd1s2 (Walk.cons (hdom2C1 u1 (hm1 u1 p1.start_mem_support))
      (p1.append (Walk.cons (hdom1C1 u2 (hm1 u2 p1.end_mem_support)).symm
        (Walk.cons (hdomK2 k21 (hmK2 k21 pK2.start_mem_support)) pK2)))))
  have hsup : q.support = pK1.support ++ [s2] ++ p1.support ++ [s1] ++ pK2.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd : (pK1.support ++ [s2] ++ p1.support ++ [s1] ++ pK2.support).Nodup := by
    have h1 := hd_all (fun x hx h2 => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      exact hnK2.1 (hmK2 x h2)) (List.nodup_singleton s1) hnK2_nd
    have h2 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hs1 | h2
      · have hs : x = s1 := List.mem_singleton.mp hs1; subst hs; exact hnC1.1 hx1
      · exact Finset.disjoint_left.mp hdC1K2 hx1 (hmK2 x h2)) hn1 h1
    have h3 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with h1' | h'
      · exact hnC1.2 (hm1 x h1')
      · rcases List.mem_append.mp h' with hs1 | h2
        · exact hs12.symm (List.mem_singleton.mp hs1)
        · exact hnK2.2 (hmK2 x h2)) (List.nodup_singleton s2) h2
    have h4 := hd_all (fun x hx h => by
      have hxK1 := hmK1 x hx
      rcases List.mem_append.mp h with hs2 | h'
      · have hs : x = s2 := List.mem_singleton.mp hs2; subst hs; exact hnK1.2 hxK1
      · rcases List.mem_append.mp h' with h1' | h''
        · exact Finset.disjoint_left.mp hdC1K1 (hm1 x h1') hxK1
        · rcases List.mem_append.mp h'' with hs1 | h2
          · have hs : x = s1 := List.mem_singleton.mp hs1; subst hs; exact hnK1.1 hxK1
          · exact Finset.disjoint_left.mp hdK12 hxK1 (hmK2 x h2)) hnK1_nd h3
    simpa only [List.append_assoc] using h4
  refine ⟨k1, k22, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | h1 | hK1 | hK2 <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **3. `AD = K1 ⊔ K2, K2 ⊆ D, B` traceable:
`p1 — s1 — (K1 ending at a1) — pB — s2 — K2` (Module #361).** -/
theorem hamPath_both_dom_C1_D_K1K2_K2D_B_trace {G : SimpleGraph V}
    {s1 s2 u1 u2 a1 b1 b2 : V} (hs12 : s1 ≠ s2)
    {C1 K1 B K2 : Finset V} (hK2ne : K2.Nonempty)
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnK1 : s1 ∉ K1 ∧ s2 ∉ K1)
    (hnB : s1 ∉ B ∧ s2 ∉ B) (hnK2 : s1 ∉ K2 ∧ s2 ∉ K2)
    (hdC1K1 : Disjoint C1 K1) (hdC1B : Disjoint C1 B) (hdC1K2 : Disjoint C1 K2)
    (hdK1B : Disjoint K1 B) (hdK12 : Disjoint K1 K2) (hdBK2 : Disjoint B K2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ K1 ∨ x ∈ B ∨ x ∈ K2)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x)
    (hdom1K1 : ∀ x ∈ K1, G.Adj s1 x)
    (hdom2B : ∀ x ∈ B, G.Adj s2 x)
    (hdom2K2 : ∀ x ∈ K2, G.Adj s2 x)
    (hcl1 : ∀ x ∈ K1, ∀ y ∈ K1, x ≠ y → G.Adj x y)
    (hcl2 : ∀ x ∈ K2, ∀ y ∈ K2, x ≠ y → G.Adj x y)
    (ha1 : a1 ∈ K1) (ha1b1 : G.Adj a1 b1)
    (p1 : G.Walk u1 u2) (pB : G.Walk b1 b2)
    (hn1 : p1.support.Nodup) (hnB_nd : pB.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  obtain ⟨k1, pK1, hnK1_nd, hmK1, hcK1⟩ := clique_walk_ending_at ha1 hcl1
  obtain ⟨k21, k22, pK2, hnK2_nd, hmK2, hcK2⟩ := clique_to_walk hK2ne hcl2
  let q : G.Walk u1 k22 :=
    p1.append (Walk.cons (hdom1C1 u2 (hm1 u2 p1.end_mem_support)).symm
      (Walk.cons (hdom1K1 k1 (hmK1 k1 pK1.start_mem_support))
        (pK1.append (Walk.cons ha1b1 (pB.append (Walk.cons
          (hdom2B b2 (hmB b2 pB.end_mem_support)).symm
          (Walk.cons (hdom2K2 k21 (hmK2 k21 pK2.start_mem_support)) pK2)))))))
  have hsup : q.support =
      p1.support ++ [s1] ++ pK1.support ++ pB.support ++ [s2] ++ pK2.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd : (p1.support ++ [s1] ++ pK1.support ++ pB.support ++ [s2] ++ pK2.support).Nodup := by
    have h1 := hd_all (fun x hx h2 => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      exact hnK2.2 (hmK2 x h2)) (List.nodup_singleton s2) hnK2_nd
    have h2 := hd_all (fun x hx h => by
      have hxB := hmB x hx
      rcases List.mem_append.mp h with hs2 | h2
      · have hs : x = s2 := List.mem_singleton.mp hs2; subst hs; exact hnB.2 hxB
      · exact Finset.disjoint_left.mp hdBK2 hxB (hmK2 x h2)) hnB_nd h1
    have h3 := hd_all (fun x hx h => by
      have hxK1 := hmK1 x hx
      rcases List.mem_append.mp h with hB | h'
      · exact Finset.disjoint_left.mp hdK1B hxK1 (hmB x hB)
      · rcases List.mem_append.mp h' with hs2 | h2
        · have hs : x = s2 := List.mem_singleton.mp hs2; subst hs; exact hnK1.2 hxK1
        · exact Finset.disjoint_left.mp hdK12 hxK1 (hmK2 x h2)) hnK1_nd h2
    have h4 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hK1 | h'
      · exact hnK1.1 (hmK1 x hK1)
      · rcases List.mem_append.mp h' with hB | h''
        · exact hnB.1 (hmB x hB)
        · rcases List.mem_append.mp h'' with hs2 | h2
          · exact hs12 (List.mem_singleton.mp hs2)
          · exact hnK2.1 (hmK2 x h2)) (List.nodup_singleton s1) h3
    have h5 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hs1 | h'
      · have hs : x = s1 := List.mem_singleton.mp hs1; subst hs; exact hnC1.1 hx1
      · rcases List.mem_append.mp h' with hK1 | h''
        · exact Finset.disjoint_left.mp hdC1K1 hx1 (hmK1 x hK1)
        · rcases List.mem_append.mp h'' with hB | h'''
          · exact Finset.disjoint_left.mp hdC1B hx1 (hmB x hB)
          · rcases List.mem_append.mp h''' with hs2 | h2
            · have hs : x = s2 := List.mem_singleton.mp hs2; subst hs; exact hnC1.2 hx1
            · exact Finset.disjoint_left.mp hdC1K2 hx1 (hmK2 x h2)) hn1 h4
    simpa only [List.append_assoc] using h5
  refine ⟨u1, k22, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | h1 | hK1 | hB | hK2 <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomDAuto
