import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2DADConnBTraceFull
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDNonClique

/-!
# WOWII Conjecture 199 — A.1: Closing `|C1| = 1, s1 ≁ s2, U = ∅, D ≠ ∅, B = B1 ⊔ B2` (Module #331)

Closes **two unconditional `B = B1 ⊔ B2` (disconnected `B`) subcases** under
`TreeLe G 4` with ZERO edges between `B1` and `B2`:

1. **`hamPath_of_deg2_D_AD_two_cliques_B_two_cliques`**:
   When `AD = K1 ⊔ K2` (two cliques, ZERO edges between `K1, K2`) AND `B = B1 ⊔ B2`
   (two cliques, ZERO edges between `B1, B2`), with `a1 ∈ K1 ∩ A`, `a2 ∈ K2 ∩ A`,
   `d2 ∈ K2 ∩ D` (`a2 ≠ d2`):
     **`v — s1 — (K1 ending at a1) — B1 — (K2 from a2 to d2) — s2 — B2`**
   is an **explicit unconditional Hamiltonian path of ALL of `G`!**
2. **`hamPath_of_deg2_D_pR_and_a_B_two_cliques`**:
   When `AD = {a} ∪ pR` (`a ∈ A`, `pR` ends at `d ∈ D`) AND `B = B1 ⊔ B2`
   (two cliques, ZERO edges between `B1, B2`):
     **`v — s1 — pR — s2 — B1 — a — B2`**
   is an **explicit unconditional Hamiltonian path of ALL of `G`!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2DBTwoCliques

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

/-- **Double-disconnected unconditional closure (Module #331):**
`v — s1 — (K1 ending at a1) — B1 — (K2 from a2 to d2) — s2 — B2`! -/
theorem hamPath_of_deg2_D_AD_two_cliques_B_two_cliques {G : SimpleGraph V}
    {v s1 s2 a1 a2 d2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {K1 K2 B1 B2 : Finset V} (hB1ne : B1.Nonempty) (hB2ne : B2.Nonempty)
    (hnK1 : v ∉ K1 ∧ s1 ∉ K1 ∧ s2 ∉ K1) (hnK2 : v ∉ K2 ∧ s1 ∉ K2 ∧ s2 ∉ K2)
    (hnB1 : v ∉ B1 ∧ s1 ∉ B1 ∧ s2 ∉ B1) (hnB2 : v ∉ B2 ∧ s1 ∉ B2 ∧ s2 ∉ B2)
    (hdK12 : Disjoint K1 K2) (hdB12 : Disjoint B1 B2)
    (hdK1B1 : Disjoint K1 B1) (hdK1B2 : Disjoint K1 B2)
    (hdK2B1 : Disjoint K2 B1) (hdK2B2 : Disjoint K2 B2)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ K1 ∨ x ∈ K2 ∨ x ∈ B1 ∨ x ∈ B2)
    (hdom1 : ∀ x ∈ K1, G.Adj s1 x) (hdom2 : ∀ x ∈ B2, G.Adj s2 x)
    (hclK1 : ∀ x ∈ K1, ∀ y ∈ K1, x ≠ y → G.Adj x y)
    (hclK2 : ∀ x ∈ K2, ∀ y ∈ K2, x ≠ y → G.Adj x y)
    (hclB1 : ∀ x ∈ B1, ∀ y ∈ B1, x ≠ y → G.Adj x y)
    (hclB2 : ∀ x ∈ B2, ∀ y ∈ B2, x ≠ y → G.Adj x y)
    (ha1 : a1 ∈ K1) (ha2 : a2 ∈ K2) (hd2 : d2 ∈ K2) (ha2d2 : a2 ≠ d2)
    (ha1B1 : ∀ b ∈ B1, G.Adj a1 b) (ha2B1 : ∀ b ∈ B1, G.Adj a2 b)
    (hd2s2 : G.Adj d2 s2) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨u1, pK1, hn1, hm1, hc1⟩ := clique_walk_ending_at ha1 hclK1
  obtain ⟨pK2, hn2, hm2, hc2⟩ := clique_walk_between ha2 hd2 ha2d2 hclK2
  obtain ⟨b11, b12, pB1, hn3, hm3, hc3⟩ := clique_to_walk hB1ne hclB1
  obtain ⟨b21, b22, pB2, hn4, hm4, hc4⟩ := clique_to_walk hB2ne hclB2
  let q : G.Walk v b22 :=
    Walk.cons hvs1.symm (Walk.cons (hdom1 u1 (hm1 u1 pK1.start_mem_support))
      (pK1.append (Walk.cons (ha1B1 b11 (hm3 b11 pB1.start_mem_support))
        (pB1.append (Walk.cons (ha2B1 b12 (hm3 b12 pB1.end_mem_support)).symm
          (pK2.append (Walk.cons hd2s2 (Walk.cons (hdom2 b21 (hm4 b21 pB2.start_mem_support)) pB2))))))))
  have hsup : q.support =
      [v, s1] ++ pK1.support ++ pB1.support ++ pK2.support ++ [s2] ++ pB2.support := by
    simp only [q, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd_all :
      ([v, s1] ++ pK1.support ++ pB1.support ++ pK2.support ++ [s2] ++ pB2.support).Nodup := by
    have h1 := hd_all (fun x hx hB2 => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      exact hnB2.2.2 (hm4 x hB2)) (List.nodup_singleton s2) hn4
    have h2 := hd_all (fun x hx h => by
      have hxK2 := hm2 x hx
      rcases List.mem_append.mp h with hs | hB2
      · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hnK2.2.2 hxK2
      · exact Finset.disjoint_left.mp hdK2B2 hxK2 (hm4 x hB2)) hn2 h1
    have h3 := hd_all (fun x hx h => by
      have hxB1 := hm3 x hx
      rcases List.mem_append.mp h with hK2 | h'
      · exact Finset.disjoint_left.mp hdK2B1 (hm2 x hK2) hxB1
      · rcases List.mem_append.mp h' with hs | hB2
        · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hnB1.2.2 hxB1
        · exact Finset.disjoint_left.mp hdB12 hxB1 (hm4 x hB2)) hn3 h2
    have h4 := hd_all (fun x hx h => by
      have hxK1 := hm1 x hx
      rcases List.mem_append.mp h with hB1 | h'
      · exact Finset.disjoint_left.mp hdK1B1 hxK1 (hm3 x hB1)
      · rcases List.mem_append.mp h' with hK2 | h''
        · exact Finset.disjoint_left.mp hdK12 hxK1 (hm2 x hK2)
        · rcases List.mem_append.mp h'' with hs | hB2
          · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hnK1.2.2 hxK1
          · exact Finset.disjoint_left.mp hdK1B2 hxK1 (hm4 x hB2)) hn1 h3
    have h5 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hK1 | h'
      · rcases hx with rfl | rfl <;> [exact hnK1.1 (hm1 _ hK1); exact hnK1.2.1 (hm1 _ hK1)]
      · rcases List.mem_append.mp h' with hB1 | h''
        · rcases hx with rfl | rfl <;> [exact hnB1.1 (hm3 _ hB1); exact hnB1.2.1 (hm3 _ hB1)]
        · rcases List.mem_append.mp h'' with hK2 | h'''
          · rcases hx with rfl | rfl <;> [exact hnK2.1 (hm2 _ hK2); exact hnK2.2.1 (hm2 _ hK2)]
          · rcases List.mem_append.mp h''' with hs | hB2
            · have hs' : x = s2 := List.mem_singleton.mp hs
              rcases hx with rfl | rfl <;> [exact G.ne_of_adj hvs2 hs'.symm; exact hs12 hs']
            · rcases hx with rfl | rfl <;> [exact hnB2.1 (hm4 _ hB2); exact hnB2.2.1 (hm4 _ hB2)])
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h4
    simpa only [List.append_assoc] using h5
  refine ⟨v, b22, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | h1 | h2 | h3 | h4
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inl (hc1 x h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hc2 x h2))))
    · exact Or.inr (Or.inr (Or.inl (hc3 x h3)))
    · simp [hc4 x h4]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Unconditional `v — s1 — pR — s2 — B1 — a — B2` (Module #331).** -/
theorem hamPath_of_deg2_D_pR_and_a_B_two_cliques {G : SimpleGraph V}
    {v s1 s2 a r1 d : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {R B1 B2 : Finset V} (hB1ne : B1.Nonempty) (hB2ne : B2.Nonempty)
    (hnR : v ∉ R ∧ s1 ∉ R ∧ s2 ∉ R)
    (hnB1 : v ∉ B1 ∧ s1 ∉ B1 ∧ s2 ∉ B1) (hnB2 : v ∉ B2 ∧ s1 ∉ B2 ∧ s2 ∉ B2)
    (ha_ne : a ≠ v ∧ a ≠ s1 ∧ a ≠ s2) (ha_not : a ∉ R ∧ a ∉ B1 ∧ a ∉ B2)
    (hdB12 : Disjoint B1 B2) (hdRB1 : Disjoint R B1) (hdRB2 : Disjoint R B2)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x = a ∨ x ∈ R ∨ x ∈ B1 ∨ x ∈ B2)
    (hs1r1 : G.Adj s1 r1) (hds2 : G.Adj d s2)
    (hdomB1 : ∀ b ∈ B1, G.Adj s2 b)
    (hclB1 : ∀ x ∈ B1, ∀ y ∈ B1, x ≠ y → G.Adj x y)
    (hclB2 : ∀ x ∈ B2, ∀ y ∈ B2, x ≠ y → G.Adj x y)
    (haB1 : ∀ b ∈ B1, G.Adj a b) (haB2 : ∀ b ∈ B2, G.Adj a b)
    (pR : G.Walk r1 d) (hn1 : pR.support.Nodup)
    (hm1 : ∀ x ∈ pR.support, x ∈ R) (hc1 : ∀ x ∈ R, x ∈ pR.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨b11, b12, pB1, hn2, hm2, hc2⟩ := clique_to_walk hB1ne hclB1
  obtain ⟨b21, b22, pB2, hn3, hm3, hc3⟩ := clique_to_walk hB2ne hclB2
  let q : G.Walk v b22 :=
    Walk.cons hvs1.symm (Walk.cons hs1r1
      (pR.append (Walk.cons hds2 (Walk.cons (hdomB1 b11 (hm2 b11 pB1.start_mem_support))
        (pB1.append (Walk.cons (haB1 b12 (hm2 b12 pB1.end_mem_support)).symm
          (Walk.cons (haB2 b21 (hm3 b21 pB2.start_mem_support)) pB2)))))))
  have hsup : q.support =
      [v, s1] ++ pR.support ++ [s2] ++ pB1.support ++ [a] ++ pB2.support := by
    simp only [q, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd_all :
      ([v, s1] ++ pR.support ++ [s2] ++ pB1.support ++ [a] ++ pB2.support).Nodup := by
    have h1 := hd_all (fun x hx hB2 => by
      have ha' : x = a := List.mem_singleton.mp hx; subst ha'; exact ha_not.2.2 (hm3 x hB2))
      (List.nodup_singleton a) hn3
    have h2 := hd_all (fun x hx h => by
      have hxB1 := hm2 x hx
      rcases List.mem_append.mp h with ha' | hB2
      · have ha'' : x = a := List.mem_singleton.mp ha'; subst ha''; exact ha_not.2.1 hxB1
      · exact Finset.disjoint_left.mp hdB12 hxB1 (hm3 x hB2)) hn2 h1
    have h3 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hB1 | h'
      · exact hnB1.2.2 (hm2 x hB1)
      · rcases List.mem_append.mp h' with ha' | hB2
        · exact ha_ne.2.2 (List.mem_singleton.mp ha').symm
        · exact hnB2.2.2 (hm3 x hB2)) (List.nodup_singleton s2) h2
    have h4 := hd_all (fun x hx h => by
      have hxR := hm1 x hx
      rcases List.mem_append.mp h with hs | h'
      · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hnR.2.2 hxR
      · rcases List.mem_append.mp h' with hB1 | h''
        · exact Finset.disjoint_left.mp hdRB1 hxR (hm2 x hB1)
        · rcases List.mem_append.mp h'' with ha' | hB2
          · have ha'' : x = a := List.mem_singleton.mp ha'; subst ha''; exact ha_not.1 hxR
          · exact Finset.disjoint_left.mp hdRB2 hxR (hm3 x hB2)) hn1 h3
    have h5 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hR | h'
      · rcases hx with rfl | rfl <;> [exact hnR.1 (hm1 _ hR); exact hnR.2.1 (hm1 _ hR)]
      · rcases List.mem_append.mp h' with hs | h''
        · have hs' : x = s2 := List.mem_singleton.mp hs
          rcases hx with rfl | rfl <;> [exact G.ne_of_adj hvs2 hs'.symm; exact hs12 hs']
        · rcases List.mem_append.mp h'' with hB1 | h'''
          · rcases hx with rfl | rfl <;> [exact hnB1.1 (hm2 _ hB1); exact hnB1.2.1 (hm2 _ hB1)]
          · rcases List.mem_append.mp h''' with ha' | hB2
            · have ha'' : x = a := List.mem_singleton.mp ha'
              rcases hx with rfl | rfl <;> [exact ha_ne.1 ha''.symm; exact ha_ne.2.1 ha''.symm]
            · rcases hx with rfl | rfl <;> [exact hnB2.1 (hm3 _ hB2); exact hnB2.2.1 (hm3 _ hB2)])
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h4
    simpa only [List.append_assoc] using h5
  refine ⟨v, b22, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | rfl | hR | h1 | h2
    · simp
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inl (hc1 x hR))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hc2 x h1))))
    · simp [hc3 x h2]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2DBTwoCliques
