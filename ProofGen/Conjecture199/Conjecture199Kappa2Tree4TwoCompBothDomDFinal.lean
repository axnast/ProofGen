import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomDAuto

/-!
# WOWII Conjecture 199 — A.1: Final `|C1| ≥ 1, Both-Dom C1, U = ∅, D ≠ ∅` Closures (Module #362)

Completes the last two `B = B1 ⊔ B2` (disconnected `B`) subcases for **ALL `|C1| ≥ 1`**
where both `s1` and `s2` dominate `C1`:

1. **`hamPath_both_dom_C1_D_K1K2_K1D_B_2cliques`** (generalizes `#344`):
   **`p1 — s1 — (K1 ending at d1) — s2 — B1 — (K2 from a2 to a2') — B2`**!
2. **`hamPath_both_dom_C1_D_AD_2cliques_B_2cliques`** (generalizes `#331`):
   **`p1 — s1 — (K1 ending at a1) — B1 — (K2 from a2 to d2) — s2 — B2`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomDFinal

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

/-- **1. `p1 — s1 — (K1 ending at d1) — s2 — B1 — (K2 from a2 to a2') — B2` (Module #362).** -/
theorem hamPath_both_dom_C1_D_K1K2_K1D_B_2cliques {G : SimpleGraph V}
    {s1 s2 u1 u2 d1 a2 a2' : V} (hs12 : s1 ≠ s2)
    {C1 K1 K2 B1 B2 : Finset V} (hB1ne : B1.Nonempty) (hB2ne : B2.Nonempty)
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnK1 : s1 ∉ K1 ∧ s2 ∉ K1) (hnK2 : s1 ∉ K2 ∧ s2 ∉ K2)
    (hnB1 : s1 ∉ B1 ∧ s2 ∉ B1) (hnB2 : s1 ∉ B2 ∧ s2 ∉ B2)
    (hdC1K1 : Disjoint C1 K1) (hdC1K2 : Disjoint C1 K2)
    (hdC1B1 : Disjoint C1 B1) (hdC1B2 : Disjoint C1 B2)
    (hdK12 : Disjoint K1 K2) (hdB12 : Disjoint B1 B2)
    (hdK1B1 : Disjoint K1 B1) (hdK1B2 : Disjoint K1 B2)
    (hdK2B1 : Disjoint K2 B1) (hdK2B2 : Disjoint K2 B2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ K1 ∨ x ∈ K2 ∨ x ∈ B1 ∨ x ∈ B2)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x)
    (hdom1K1 : ∀ x ∈ K1, G.Adj s1 x) (hdomB1 : ∀ x ∈ B1, G.Adj s2 x)
    (hclK1 : ∀ x ∈ K1, ∀ y ∈ K1, x ≠ y → G.Adj x y)
    (hclK2 : ∀ x ∈ K2, ∀ y ∈ K2, x ≠ y → G.Adj x y)
    (hclB1 : ∀ x ∈ B1, ∀ y ∈ B1, x ≠ y → G.Adj x y)
    (hclB2 : ∀ x ∈ B2, ∀ y ∈ B2, x ≠ y → G.Adj x y)
    (hd1 : d1 ∈ K1) (hd1s2 : G.Adj d1 s2)
    (ha2 : a2 ∈ K2) (ha2' : a2' ∈ K2) (haa : a2 ≠ a2')
    (ha2B1 : ∀ b ∈ B1, G.Adj a2 b) (ha2'B2 : ∀ b ∈ B2, G.Adj a2' b)
    (p1 : G.Walk u1 u2) (hn1 : p1.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  obtain ⟨k1, pK1, hnK1_nd, hmK1, hcK1⟩ := clique_walk_ending_at hd1 hclK1
  obtain ⟨pK2, hnK2_nd, hmK2, hcK2⟩ := clique_walk_between ha2 ha2' haa hclK2
  obtain ⟨b11, b12, pB1, hnB1_nd, hmB1, hcB1⟩ := clique_to_walk hB1ne hclB1
  obtain ⟨b21, b22, pB2, hnB2_nd, hmB2, hcB2⟩ := clique_to_walk hB2ne hclB2
  let q : G.Walk u1 b22 :=
    p1.append (Walk.cons (hdom1C1 u2 (hm1 u2 p1.end_mem_support)).symm
      (Walk.cons (hdom1K1 k1 (hmK1 k1 pK1.start_mem_support))
        (pK1.append (Walk.cons hd1s2 (Walk.cons (hdomB1 b11 (hmB1 b11 pB1.start_mem_support))
          (pB1.append (Walk.cons (ha2B1 b12 (hmB1 b12 pB1.end_mem_support)).symm
            (pK2.append (Walk.cons (ha2'B2 b21 (hmB2 b21 pB2.start_mem_support)) pB2)))))))))
  have hsup : q.support =
      p1.support ++ [s1] ++ pK1.support ++ [s2] ++ pB1.support ++ pK2.support ++ pB2.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd :
      (p1.support ++ [s1] ++ pK1.support ++ [s2] ++ pB1.support ++ pK2.support ++ pB2.support).Nodup := by
    have h1 := hd_all (fun x hx hB2 =>
      Finset.disjoint_left.mp hdK2B2 (hmK2 x hx) (hmB2 x hB2)) hnK2_nd hnB2_nd
    have h2 := hd_all (fun x hx h => by
      have hxB1 := hmB1 x hx
      rcases List.mem_append.mp h with hK2 | hB2
      · exact Finset.disjoint_left.mp hdK2B1 (hmK2 x hK2) hxB1
      · exact Finset.disjoint_left.mp hdB12 hxB1 (hmB2 x hB2)) hnB1_nd h1
    have h3 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hB1 | h'
      · exact hnB1.2 (hmB1 x hB1)
      · rcases List.mem_append.mp h' with hK2 | hB2
        · exact hnK2.2 (hmK2 x hK2)
        · exact hnB2.2 (hmB2 x hB2)) (List.nodup_singleton s2) h2
    have h4 := hd_all (fun x hx h => by
      have hxK1 := hmK1 x hx
      rcases List.mem_append.mp h with hs2 | h'
      · have hs : x = s2 := List.mem_singleton.mp hs2; subst hs; exact hnK1.2 hxK1
      · rcases List.mem_append.mp h' with hB1 | h''
        · exact Finset.disjoint_left.mp hdK1B1 hxK1 (hmB1 x hB1)
        · rcases List.mem_append.mp h'' with hK2 | hB2
          · exact Finset.disjoint_left.mp hdK12 hxK1 (hmK2 x hK2)
          · exact Finset.disjoint_left.mp hdK1B2 hxK1 (hmB2 x hB2)) hnK1_nd h3
    have h5 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hK1 | h'
      · exact hnK1.1 (hmK1 x hK1)
      · rcases List.mem_append.mp h' with hs2 | h''
        · exact hs12 (List.mem_singleton.mp hs2)
        · rcases List.mem_append.mp h'' with hB1 | h'''
          · exact hnB1.1 (hmB1 x hB1)
          · rcases List.mem_append.mp h''' with hK2 | hB2
            · exact hnK2.1 (hmK2 x hK2)
            · exact hnB2.1 (hmB2 x hB2)) (List.nodup_singleton s1) h4
    have h6 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hs1 | h'
      · have hs : x = s1 := List.mem_singleton.mp hs1; subst hs; exact hnC1.1 hx1
      · rcases List.mem_append.mp h' with hK1 | h''
        · exact Finset.disjoint_left.mp hdC1K1 hx1 (hmK1 x hK1)
        · rcases List.mem_append.mp h'' with hs2 | h'''
          · have hs : x = s2 := List.mem_singleton.mp hs2; subst hs; exact hnC1.2 hx1
          · rcases List.mem_append.mp h''' with hB1 | h''''
            · exact Finset.disjoint_left.mp hdC1B1 hx1 (hmB1 x hB1)
            · rcases List.mem_append.mp h'''' with hK2 | hB2
              · exact Finset.disjoint_left.mp hdC1K2 hx1 (hmK2 x hK2)
              · exact Finset.disjoint_left.mp hdC1B2 hx1 (hmB2 x hB2)) hn1 h5
    simpa only [List.append_assoc] using h6
  refine ⟨u1, b22, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | h1 | hK1 | hK2 | hB1 | hB2 <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **2. `p1 — s1 — (K1 ending at a1) — B1 — (K2 from a2 to d2) — s2 — B2` (Module #362).** -/
theorem hamPath_both_dom_C1_D_AD_2cliques_B_2cliques {G : SimpleGraph V}
    {s1 s2 u1 u2 a1 a2 d2 : V} (hs12 : s1 ≠ s2)
    {C1 K1 K2 B1 B2 : Finset V} (hB1ne : B1.Nonempty) (hB2ne : B2.Nonempty)
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnK1 : s1 ∉ K1 ∧ s2 ∉ K1) (hnK2 : s1 ∉ K2 ∧ s2 ∉ K2)
    (hnB1 : s1 ∉ B1 ∧ s2 ∉ B1) (hnB2 : s1 ∉ B2 ∧ s2 ∉ B2)
    (hdC1K1 : Disjoint C1 K1) (hdC1K2 : Disjoint C1 K2)
    (hdC1B1 : Disjoint C1 B1) (hdC1B2 : Disjoint C1 B2)
    (hdK12 : Disjoint K1 K2) (hdB12 : Disjoint B1 B2)
    (hdK1B1 : Disjoint K1 B1) (hdK1B2 : Disjoint K1 B2)
    (hdK2B1 : Disjoint K2 B1) (hdK2B2 : Disjoint K2 B2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ K1 ∨ x ∈ K2 ∨ x ∈ B1 ∨ x ∈ B2)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x)
    (hdom1K1 : ∀ x ∈ K1, G.Adj s1 x) (hdomB2 : ∀ x ∈ B2, G.Adj s2 x)
    (hclK1 : ∀ x ∈ K1, ∀ y ∈ K1, x ≠ y → G.Adj x y)
    (hclK2 : ∀ x ∈ K2, ∀ y ∈ K2, x ≠ y → G.Adj x y)
    (hclB1 : ∀ x ∈ B1, ∀ y ∈ B1, x ≠ y → G.Adj x y)
    (hclB2 : ∀ x ∈ B2, ∀ y ∈ B2, x ≠ y → G.Adj x y)
    (ha1 : a1 ∈ K1) (ha2 : a2 ∈ K2) (hd2 : d2 ∈ K2) (ha2d2 : a2 ≠ d2)
    (ha1B1 : ∀ b ∈ B1, G.Adj a1 b) (ha2B1 : ∀ b ∈ B1, G.Adj a2 b)
    (hd2s2 : G.Adj d2 s2)
    (p1 : G.Walk u1 u2) (hn1 : p1.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  obtain ⟨k1, pK1, hnK1_nd, hmK1, hcK1⟩ := clique_walk_ending_at ha1 hclK1
  obtain ⟨pK2, hnK2_nd, hmK2, hcK2⟩ := clique_walk_between ha2 hd2 ha2d2 hclK2
  obtain ⟨b11, b12, pB1, hnB1_nd, hmB1, hcB1⟩ := clique_to_walk hB1ne hclB1
  obtain ⟨b21, b22, pB2, hnB2_nd, hmB2, hcB2⟩ := clique_to_walk hB2ne hclB2
  let q : G.Walk u1 b22 :=
    p1.append (Walk.cons (hdom1C1 u2 (hm1 u2 p1.end_mem_support)).symm
      (Walk.cons (hdom1K1 k1 (hmK1 k1 pK1.start_mem_support))
        (pK1.append (Walk.cons (ha1B1 b11 (hmB1 b11 pB1.start_mem_support))
          (pB1.append (Walk.cons (ha2B1 b12 (hmB1 b12 pB1.end_mem_support)).symm
            (pK2.append (Walk.cons hd2s2
              (Walk.cons (hdomB2 b21 (hmB2 b21 pB2.start_mem_support)) pB2)))))))))
  have hsup : q.support =
      p1.support ++ [s1] ++ pK1.support ++ pB1.support ++ pK2.support ++ [s2] ++ pB2.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd :
      (p1.support ++ [s1] ++ pK1.support ++ pB1.support ++ pK2.support ++ [s2] ++ pB2.support).Nodup := by
    have h1 := hd_all (fun x hx hB2 => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      exact hnB2.2 (hmB2 x hB2)) (List.nodup_singleton s2) hnB2_nd
    have h2 := hd_all (fun x hx h => by
      have hxK2 := hmK2 x hx
      rcases List.mem_append.mp h with hs2 | hB2
      · have hs : x = s2 := List.mem_singleton.mp hs2; subst hs; exact hnK2.2 hxK2
      · exact Finset.disjoint_left.mp hdK2B2 hxK2 (hmB2 x hB2)) hnK2_nd h1
    have h3 := hd_all (fun x hx h => by
      have hxB1 := hmB1 x hx
      rcases List.mem_append.mp h with hK2 | h'
      · exact Finset.disjoint_left.mp hdK2B1 (hmK2 x hK2) hxB1
      · rcases List.mem_append.mp h' with hs2 | hB2
        · have hs : x = s2 := List.mem_singleton.mp hs2; subst hs; exact hnB1.2 hxB1
        · exact Finset.disjoint_left.mp hdB12 hxB1 (hmB2 x hB2)) hnB1_nd h2
    have h4 := hd_all (fun x hx h => by
      have hxK1 := hmK1 x hx
      rcases List.mem_append.mp h with hB1 | h'
      · exact Finset.disjoint_left.mp hdK1B1 hxK1 (hmB1 x hB1)
      · rcases List.mem_append.mp h' with hK2 | h''
        · exact Finset.disjoint_left.mp hdK12 hxK1 (hmK2 x hK2)
        · rcases List.mem_append.mp h'' with hs2 | hB2
          · have hs : x = s2 := List.mem_singleton.mp hs2; subst hs; exact hnK1.2 hxK1
          · exact Finset.disjoint_left.mp hdK1B2 hxK1 (hmB2 x hB2)) hnK1_nd h3
    have h5 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hK1 | h'
      · exact hnK1.1 (hmK1 x hK1)
      · rcases List.mem_append.mp h' with hB1 | h''
        · exact hnB1.1 (hmB1 x hB1)
        · rcases List.mem_append.mp h'' with hK2 | h'''
          · exact hnK2.1 (hmK2 x hK2)
          · rcases List.mem_append.mp h''' with hs2 | hB2
            · exact hs12 (List.mem_singleton.mp hs2)
            · exact hnB2.1 (hmB2 x hB2)) (List.nodup_singleton s1) h4
    have h6 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hs1 | h'
      · have hs : x = s1 := List.mem_singleton.mp hs1; subst hs; exact hnC1.1 hx1
      · rcases List.mem_append.mp h' with hK1 | h''
        · exact Finset.disjoint_left.mp hdC1K1 hx1 (hmK1 x hK1)
        · rcases List.mem_append.mp h'' with hB1 | h'''
          · exact Finset.disjoint_left.mp hdC1B1 hx1 (hmB1 x hB1)
          · rcases List.mem_append.mp h''' with hK2 | h''''
            · exact Finset.disjoint_left.mp hdC1K2 hx1 (hmK2 x hK2)
            · rcases List.mem_append.mp h'''' with hs2 | hB2
              · have hs : x = s2 := List.mem_singleton.mp hs2; subst hs; exact hnC1.2 hx1
              · exact Finset.disjoint_left.mp hdC1B2 hx1 (hmB2 x hB2)) hn1 h5
    simpa only [List.append_assoc] using h6
  refine ⟨u1, b22, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | h1 | hK1 | hK2 | hB1 | hB2 <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomDFinal
