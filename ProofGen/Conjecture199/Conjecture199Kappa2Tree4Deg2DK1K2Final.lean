import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2DBTwoCliques

/-!
# WOWII Conjecture 199 — A.1: Closing the Final `|C1| = 1, s1 ≁ s2, U = ∅, D ≠ ∅` Subcases (Module #344)

Closes **BOTH** remaining `AD = K1 ⊔ K2` subcases unconditionally (ZERO edges
between `K1` and `K2`, ZERO edges between `B1` and `B2`!):

1. **`hamPath_of_deg2_D_AD_K1K2_bothA_B_trace`**:
   `AD = K1 ⊔ K2` (two cliques), `B` traceable (`pB : b1 — ... — b2`, ANY `|B| ≥ 1`),
   `a1 ∈ K1` hits `b1`, `a2 ∈ K2` hits `b2` (both automatic by **#268** when `a1, a2 ∈ A`!):
     **`s2 — v — s1 — (K1 ending at a1) — pB — (K2 starting at a2)`**!
2. **`hamPath_of_deg2_D_AD_K1K2_K1D_B_two_cliques`**:
   `AD = K1 ⊔ K2` (two cliques), `B = B1 ⊔ B2` (two cliques, ZERO `B1–B2` edges),
   `d1 ∈ K1 ∩ D` (`d1 ~ s2`), `a2, a2' ∈ K2` distinct both hitting `B1, B2`
   (automatic by **#268** when `a2, a2' ∈ A`!):
     **`v — s1 — (K1 ending at d1) — s2 — B1 — (K2 from a2 to a2') — B2`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2DK1K2Final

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

/-- **Unconditional `s2 — v — s1 — (K1 ending at a1) — pB — (K2 starting at a2)` (Module #344).** -/
theorem hamPath_of_deg2_D_AD_K1K2_bothA_B_trace {G : SimpleGraph V}
    {v s1 s2 a1 a2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {K1 B K2 : Finset V}
    (hnK1 : v ∉ K1 ∧ s1 ∉ K1 ∧ s2 ∉ K1)
    (hnB : v ∉ B ∧ s1 ∉ B ∧ s2 ∉ B)
    (hnK2 : v ∉ K2 ∧ s1 ∉ K2 ∧ s2 ∉ K2)
    (hdK1B : Disjoint K1 B) (hdK12 : Disjoint K1 K2) (hdBK2 : Disjoint B K2)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ K1 ∨ x ∈ B ∨ x ∈ K2)
    (hdom1 : ∀ x ∈ K1, G.Adj s1 x)
    (hcl1 : ∀ x ∈ K1, ∀ y ∈ K1, x ≠ y → G.Adj x y)
    (hcl2 : ∀ x ∈ K2, ∀ y ∈ K2, x ≠ y → G.Adj x y)
    (ha1 : a1 ∈ K1) (ha2 : a2 ∈ K2)
    (ha1b1 : G.Adj a1 b1) (hb2a2 : G.Adj b2 a2)
    (pB : G.Walk b1 b2) (hnB_nd : pB.support.Nodup)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨u1, p1, hn1, hm1, hc1⟩ := clique_walk_ending_at ha1 hcl1
  obtain ⟨u2, p2r, hn2r, hm2r, hc2r⟩ := clique_walk_ending_at ha2 hcl2
  let p2 : G.Walk a2 u2 := p2r.reverse
  have hn2 : p2.support.Nodup := by
    rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hn2r
  have hm2 : ∀ x ∈ p2.support, x ∈ K2 := fun x hx =>
    hm2r x (List.mem_reverse.mp (Walk.support_reverse p2r ▸ hx))
  have hc2 : ∀ x ∈ K2, x ∈ p2.support := fun x hx =>
    (Walk.support_reverse p2r).symm ▸ List.mem_reverse.mpr (hc2r x hx)
  let q : G.Walk s2 u2 :=
    Walk.cons hvs2 (Walk.cons hvs1.symm
      (Walk.cons (hdom1 u1 (hm1 u1 p1.start_mem_support))
        (p1.append (Walk.cons ha1b1 (pB.append (Walk.cons hb2a2 p2))))))
  have hsup : q.support = [s2, v, s1] ++ p1.support ++ pB.support ++ p2.support := by
    simp only [q, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd_all : ([s2, v, s1] ++ p1.support ++ pB.support ++ p2.support).Nodup := by
    have h1 := hd_all (fun x hx h2 =>
      Finset.disjoint_left.mp hdBK2 (hmB x hx) (hm2 x h2)) hnB_nd hn2
    have h2 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hB | h2'
      · exact Finset.disjoint_left.mp hdK1B hx1 (hmB x hB)
      · exact Finset.disjoint_left.mp hdK12 hx1 (hm2 x h2')) hn1 h1
    have h3 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with h1' | h'
      · rcases hx with rfl | rfl | rfl <;>
          [exact hnK1.2.2 (hm1 _ h1'); exact hnK1.1 (hm1 _ h1'); exact hnK1.2.1 (hm1 _ h1')]
      · rcases List.mem_append.mp h' with hB | h2'
        · rcases hx with rfl | rfl | rfl <;>
            [exact hnB.2.2 (hmB _ hB); exact hnB.1 (hmB _ hB); exact hnB.2.1 (hmB _ hB)]
        · rcases hx with rfl | rfl | rfl <;>
            [exact hnK2.2.2 (hm2 _ h2'); exact hnK2.1 (hm2 _ h2'); exact hnK2.2.1 (hm2 _ h2')])
      (List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
        List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩⟩) h2
    simpa only [List.append_assoc] using h3
  refine ⟨s2, u2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | h1 | hB | h2
    · simp
    · simp
    · simp
    · simp [hc1 x h1]
    · simp [hcB x hB]
    · simp [hc2 x h2]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Unconditional `v — s1 — (K1 ending at d1) — s2 — B1 — (K2 from a2 to a2') — B2` (Module #344).** -/
theorem hamPath_of_deg2_D_AD_K1K2_K1D_B_two_cliques {G : SimpleGraph V}
    {v s1 s2 d1 a2 a2' : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {K1 K2 B1 B2 : Finset V} (hB1ne : B1.Nonempty) (hB2ne : B2.Nonempty)
    (hnK1 : v ∉ K1 ∧ s1 ∉ K1 ∧ s2 ∉ K1) (hnK2 : v ∉ K2 ∧ s1 ∉ K2 ∧ s2 ∉ K2)
    (hnB1 : v ∉ B1 ∧ s1 ∉ B1 ∧ s2 ∉ B1) (hnB2 : v ∉ B2 ∧ s1 ∉ B2 ∧ s2 ∉ B2)
    (hdK12 : Disjoint K1 K2) (hdB12 : Disjoint B1 B2)
    (hdK1B1 : Disjoint K1 B1) (hdK1B2 : Disjoint K1 B2)
    (hdK2B1 : Disjoint K2 B1) (hdK2B2 : Disjoint K2 B2)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ K1 ∨ x ∈ K2 ∨ x ∈ B1 ∨ x ∈ B2)
    (hdom1 : ∀ x ∈ K1, G.Adj s1 x) (hdomB1 : ∀ x ∈ B1, G.Adj s2 x)
    (hclK1 : ∀ x ∈ K1, ∀ y ∈ K1, x ≠ y → G.Adj x y)
    (hclK2 : ∀ x ∈ K2, ∀ y ∈ K2, x ≠ y → G.Adj x y)
    (hclB1 : ∀ x ∈ B1, ∀ y ∈ B1, x ≠ y → G.Adj x y)
    (hclB2 : ∀ x ∈ B2, ∀ y ∈ B2, x ≠ y → G.Adj x y)
    (hd1 : d1 ∈ K1) (hd1s2 : G.Adj d1 s2)
    (ha2 : a2 ∈ K2) (ha2' : a2' ∈ K2) (haa : a2 ≠ a2')
    (ha2B1 : ∀ b ∈ B1, G.Adj a2 b) (ha2'B2 : ∀ b ∈ B2, G.Adj a2' b) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨u1, pK1, hn1, hm1, hc1⟩ := clique_walk_ending_at hd1 hclK1
  obtain ⟨pK2, hn2, hm2, hc2⟩ := clique_walk_between ha2 ha2' haa hclK2
  obtain ⟨b11, b12, pB1, hn3, hm3, hc3⟩ := clique_to_walk hB1ne hclB1
  obtain ⟨b21, b22, pB2, hn4, hm4, hc4⟩ := clique_to_walk hB2ne hclB2
  let q : G.Walk v b22 :=
    Walk.cons hvs1.symm (Walk.cons (hdom1 u1 (hm1 u1 pK1.start_mem_support))
      (pK1.append (Walk.cons hd1s2 (Walk.cons (hdomB1 b11 (hm3 b11 pB1.start_mem_support))
        (pB1.append (Walk.cons (ha2B1 b12 (hm3 b12 pB1.end_mem_support)).symm
          (pK2.append (Walk.cons (ha2'B2 b21 (hm4 b21 pB2.start_mem_support)) pB2))))))))
  have hsup : q.support =
      [v, s1] ++ pK1.support ++ [s2] ++ pB1.support ++ pK2.support ++ pB2.support := by
    simp only [q, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd_all :
      ([v, s1] ++ pK1.support ++ [s2] ++ pB1.support ++ pK2.support ++ pB2.support).Nodup := by
    have h1 := hd_all (fun x hx hB2 =>
      Finset.disjoint_left.mp hdK2B2 (hm2 x hx) (hm4 x hB2)) hn2 hn4
    have h2 := hd_all (fun x hx h => by
      have hxB1 := hm3 x hx
      rcases List.mem_append.mp h with hK2 | hB2
      · exact Finset.disjoint_left.mp hdK2B1 (hm2 x hK2) hxB1
      · exact Finset.disjoint_left.mp hdB12 hxB1 (hm4 x hB2)) hn3 h1
    have h3 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hB1 | h'
      · exact hnB1.2.2 (hm3 x hB1)
      · rcases List.mem_append.mp h' with hK2 | hB2
        · exact hnK2.2.2 (hm2 x hK2)
        · exact hnB2.2.2 (hm4 x hB2)) (List.nodup_singleton s2) h2
    have h4 := hd_all (fun x hx h => by
      have hxK1 := hm1 x hx
      rcases List.mem_append.mp h with hs | h'
      · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hnK1.2.2 hxK1
      · rcases List.mem_append.mp h' with hB1 | h''
        · exact Finset.disjoint_left.mp hdK1B1 hxK1 (hm3 x hB1)
        · rcases List.mem_append.mp h'' with hK2 | hB2
          · exact Finset.disjoint_left.mp hdK12 hxK1 (hm2 x hK2)
          · exact Finset.disjoint_left.mp hdK1B2 hxK1 (hm4 x hB2)) hn1 h3
    have h5 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hK1 | h'
      · rcases hx with rfl | rfl <;> [exact hnK1.1 (hm1 _ hK1); exact hnK1.2.1 (hm1 _ hK1)]
      · rcases List.mem_append.mp h' with hs | h''
        · have hs' : x = s2 := List.mem_singleton.mp hs
          rcases hx with rfl | rfl <;> [exact G.ne_of_adj hvs2 hs'.symm; exact hs12 hs']
        · rcases List.mem_append.mp h'' with hB1 | h'''
          · rcases hx with rfl | rfl <;> [exact hnB1.1 (hm3 _ hB1); exact hnB1.2.1 (hm3 _ hB1)]
          · rcases List.mem_append.mp h''' with hK2 | hB2
            · rcases hx with rfl | rfl <;> [exact hnK2.1 (hm2 _ hK2); exact hnK2.2.1 (hm2 _ hK2)]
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
    · simp [hc1 x h1]
    · simp [hc2 x h2]
    · simp [hc3 x h3]
    · simp [hc4 x h4]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2DK1K2Final
