import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDTwoCliquesClose
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompSameAuto

/-!
# WOWII Conjecture 199 — A.1: Closing `AD = K1 ⊔ K2, K2 ⊆ D` With ZERO `B–K2` Edges (Module #336)

**Completes Gap 1 (`AD = K1 ⊔ K2, K2 ⊆ D`, AND `K1 ⊆ D`) unconditionally!!**

1. **`hamPath_of_deg2_D_AD_K1K2_K2_in_D_B_trace`**:
   When `AD = K1 ⊔ K2` (two cliques, ZERO edges between `K1, K2`), `K2 ⊆ D`
   (`s2` dominates `K2`), `B` is traceable (`pB` from `b1` to `b2`), `s2` dominates
   `B`, `s1` dominates `K1`, and `a1 ∈ K1` hits `b1` (automatic by **#268** when
   `a1 ∈ A`!):
     **`v — s1 — (clique K1 ending at a1) — pB — s2 — (clique K2)`**
   is an **explicit unconditional Hamiltonian path of ALL of `G`** — requiring
   **ZERO edges between `B` and `K2`** and **ZERO edges between `K1` and `K2`!!**
2. **`hamPath_of_deg2_D_A_empty_auto`**:
   When `A = ∅` (so **`s2` dominates ALL of `C2 = D ∪ B`** — including `K1 ⊆ D`
   and `K2 ⊆ D`!), `{s1, s2}` is a **same-domination `2`-cut** with `s2` dominating
   both `{v}` and `C2`, **100% unconditionally closed by #335 (`hamPath_of_two_cut_same_dom_FULL`)!!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2DK2NoBridge

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose
open ProofGen.Conjecture199.Kappa2Tree4TwoCompSameAuto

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

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Unconditional `v — s1 — (clique K1 ending at a1) — pB — s2 — (clique K2)` (Module #336):**
ZERO edges between `B, K2` and ZERO edges between `K1, K2` required! -/
theorem hamPath_of_deg2_D_AD_K1K2_K2_in_D_B_trace {G : SimpleGraph V}
    {v s1 s2 a1 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {K1 B K2 : Finset V} (hK2ne : K2.Nonempty)
    (hnK1 : v ∉ K1 ∧ s1 ∉ K1 ∧ s2 ∉ K1)
    (hnB : v ∉ B ∧ s1 ∉ B ∧ s2 ∉ B)
    (hnK2 : v ∉ K2 ∧ s1 ∉ K2 ∧ s2 ∉ K2)
    (hdK1B : Disjoint K1 B) (hdK12 : Disjoint K1 K2) (hdBK2 : Disjoint B K2)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ K1 ∨ x ∈ B ∨ x ∈ K2)
    (hdom1 : ∀ x ∈ K1, G.Adj s1 x)
    (hdomB : ∀ x ∈ B, G.Adj s2 x)
    (hdomK2 : ∀ x ∈ K2, G.Adj s2 x)
    (hcl1 : ∀ x ∈ K1, ∀ y ∈ K1, x ≠ y → G.Adj x y)
    (hcl2 : ∀ x ∈ K2, ∀ y ∈ K2, x ≠ y → G.Adj x y)
    (ha1 : a1 ∈ K1) (ha1b1 : G.Adj a1 b1)
    (pB : G.Walk b1 b2) (hnB_nd : pB.support.Nodup)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨u1, p1, hn1, hm1, hc1⟩ := clique_walk_ending_at ha1 hcl1
  have hL2 : K2.toList ≠ [] := by simp [hK2ne.ne_empty]
  obtain ⟨p2, hp2⟩ := list_clique_walk K2.toList hL2 (Finset.nodup_toList K2)
    (fun x hx y hy hxy => hcl2 x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
  have hm2 : ∀ x ∈ p2.support, x ∈ K2 := fun x hx => Finset.mem_toList.mp (hp2 ▸ hx)
  have hc2 : ∀ x ∈ K2, x ∈ p2.support := fun x hx => by rw [hp2]; exact Finset.mem_toList.mpr hx
  have hn2 : p2.support.Nodup := by rw [hp2]; exact Finset.nodup_toList K2
  have hs1u1 : G.Adj s1 u1 := hdom1 u1 (hm1 u1 p1.start_mem_support)
  have hb2s2 : G.Adj b2 s2 := (hdomB b2 (hmB b2 pB.end_mem_support)).symm
  have hs2h2 : G.Adj s2 (K2.toList.head hL2) :=
    hdomK2 _ (Finset.mem_toList.mp (List.head_mem hL2))
  let q : G.Walk v (K2.toList.getLast hL2) :=
    Walk.cons hvs1.symm (Walk.cons hs1u1 (p1.append (Walk.cons ha1b1
      (pB.append (Walk.cons hb2s2 (Walk.cons hs2h2 p2))))))
  have hsup : q.support = [v, s1] ++ p1.support ++ pB.support ++ [s2] ++ p2.support := by
    simp only [q, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd_all : ([v, s1] ++ p1.support ++ pB.support ++ [s2] ++ p2.support).Nodup := by
    have h1 := hd_all (fun x hx h2 => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      exact hnK2.2.2 (hm2 x h2)) (List.nodup_singleton s2) hn2
    have h2 := hd_all (fun x hx h => by
      have hxB := hmB x hx
      rcases List.mem_append.mp h with hs | h2
      · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hnB.2.2 hxB
      · exact Finset.disjoint_left.mp hdBK2 hxB (hm2 x h2)) hnB_nd h1
    have h3 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hB | h'
      · exact Finset.disjoint_left.mp hdK1B hx1 (hmB x hB)
      · rcases List.mem_append.mp h' with hs | h2
        · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hnK1.2.2 hx1
        · exact Finset.disjoint_left.mp hdK12 hx1 (hm2 x h2)) hn1 h2
    have h4 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with h1' | h'
      · rcases hx with rfl | rfl <;> [exact hnK1.1 (hm1 _ h1'); exact hnK1.2.1 (hm1 _ h1')]
      · rcases List.mem_append.mp h' with hB | h''
        · rcases hx with rfl | rfl <;> [exact hnB.1 (hmB _ hB); exact hnB.2.1 (hmB _ hB)]
        · rcases List.mem_append.mp h'' with hs | h2
          · have hs' : x = s2 := List.mem_singleton.mp hs
            rcases hx with rfl | rfl <;> [exact G.ne_of_adj hvs2 hs'.symm; exact hs12 hs']
          · rcases hx with rfl | rfl <;> [exact hnK2.1 (hm2 _ h2); exact hnK2.2.1 (hm2 _ h2)])
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h3
    simpa only [List.append_assoc] using h4
  refine ⟨v, K2.toList.getLast hL2, q, ?_⟩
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
    · exact Or.inr (Or.inl (hc1 x h1))
    · exact Or.inr (Or.inr (Or.inl (hcB x hB)))
    · simp [hc2 x h2]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Unconditional closure of `A = ∅` (including `K1, K2 ⊆ D`) via #335 (Module #336):**
`s2` dominates both `{v}` and `C2 = D ∪ B`, so it is a same-domination `2`-cut! -/
theorem hamPath_of_deg2_D_A_empty_auto {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {v s1 s2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    {C2 : Finset V} (hC2ne : C2.Nonempty)
    (hC2conn : (G.induce (C2 : Set V)).Connected)
    (hvC2 : v ∉ C2) (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (hcover : ∀ x : V, x = s2 ∨ x = s1 ∨ x = v ∨ x ∈ C2)
    (hdom2 : ∀ x ∈ C2, G.Adj s2 x) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian :=
  hamPath_of_two_cut_same_dom_FULL hG hκ2 htree hs12.symm
    (Finset.singleton_nonempty v) hC2ne
    (by exact { preconnected := fun x y => by
                  have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.property).trans
                    (Finset.mem_singleton.mp y.property).symm)
                  rw [this]
                nonempty := ⟨⟨v, Finset.mem_singleton_self v⟩⟩ })
    hC2conn
    (by simp [G.ne_of_adj hvs2]) (by simp [G.ne_of_adj hvs1])
    hs2C2 hs1C2
    (Finset.disjoint_singleton_left.mpr hvC2)
    (fun x => by
      rcases hcover x with rfl | rfl | rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton_self _)))
      · exact Or.inr (Or.inr (Or.inr h2)))
    (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hvs2)
    hdom2
    (fun x hx y hy hxy => by
      rw [Finset.mem_singleton.mp hx] at hxy
      rcases hv_nbr y hxy with rfl | rfl
      · exact hs1C2 hy
      · exact hs2C2 hy)
    (fun x hx y _ hxy => by
      rw [Finset.mem_singleton.mp hx] at hxy
      exact (hv_nbr y hxy).symm)
    (fun x hx y hy hxy => by
      rcases hcover y with rfl | rfl | rfl | h2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        rcases hv_nbr x hxy.symm with rfl | rfl
        · exact hs1C2 hx
        · exact hs2C2 hx
      · exact absurd h2 hy)

end ProofGen.Conjecture199.Kappa2Tree4Deg2DK2NoBridge
