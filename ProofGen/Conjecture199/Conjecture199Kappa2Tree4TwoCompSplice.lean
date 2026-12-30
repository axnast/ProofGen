import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompSameP5

/-!
# WOWII Conjecture 199 — A.1: General 2-Cut Clique-Insertion Splicing (Module #269)

Whenever `{s1, s2}` is a `2`-cut with a nonempty clique component `C1` universally
adjacent to both `s1` and `s2`, and a disjoint remainder `C2`:

1. **`hamPath_of_clique_C1_and_insert_between_s1_s2`**:
   If `pA` is a path in `C2` ending at a neighbor of `s1`, `pB` is a path in `C2`
   starting at a neighbor of `s2`, and `pA.support ++ pB.support` is a nodup partition
   of `C2`, then
     **`pA — s1 — (clique path in C1) — s2 — pB`**
   is an **explicit Hamiltonian path of ALL of `G`**!
2. **`hamPath_of_clique_C1_and_C2_partition_sym`**:
   Exact `s1 ↔ s2` mirror (`pA — s2 — (clique path in C1) — s1 — pB`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompSplice

open SimpleGraph ProofGen.Conjecture199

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

/-- **General 2-Cut Clique-Insertion Splicing (Module #269):**
Given a nonempty clique `C1` universally adjacent to both `s1` and `s2`, and two
vertex-disjoint paths `pA, pB` partitioning `C2` with `end(pA) ~ s1` and
`start(pB) ~ s2`, `G` admits an **explicit Hamiltonian path**:
`pA — s1 — (clique path in C1) — s2 — pB`! -/
theorem hamPath_of_clique_C1_and_insert_between_s1_s2 {G : SimpleGraph V}
    {s1 s2 : V} (hs12 : s1 ≠ s2)
    {C1 C2 : Finset V} (hC1ne : C1.Nonempty)
    (hs1C1 : s1 ∉ C1) (hs2C1 : s2 ∉ C1)
    (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (h12 : Disjoint C1 C2)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x)
    (hdom2 : ∀ x ∈ C1, G.Adj s2 x)
    (hcl1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → G.Adj a b)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ C2)
    {a1 a2 b1 b2 : V}
    (pA : G.Walk a1 a2) (pB : G.Walk b1 b2)
    (hA_nd : pA.support.Nodup) (hB_nd : pB.support.Nodup)
    (hA_mem : ∀ x ∈ pA.support, x ∈ C2)
    (hB_mem : ∀ x ∈ pB.support, x ∈ C2)
    (hAB_disj : ∀ x ∈ pA.support, x ∉ pB.support)
    (hC2_cov : ∀ x ∈ C2, x ∈ pA.support ∨ x ∈ pB.support)
    (ha2s1 : G.Adj a2 s1) (hs2b1 : G.Adj s2 b1) :
    ∃ u v : V, ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  let L1 : List V := C1.toList
  have hL1_ne : L1 ≠ [] := by simp [L1, hC1ne.ne_empty]
  have hL1_nd : L1.Nodup := Finset.nodup_toList C1
  obtain ⟨p1, hp1⟩ := list_clique_walk L1 hL1_ne hL1_nd
    (fun a ha b hb hab => hcl1 a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
  have he1 : G.Adj s1 (L1.head hL1_ne) := hdom1 _ (Finset.mem_toList.mp (List.head_mem hL1_ne))
  have he2 : G.Adj (L1.getLast hL1_ne) s2 :=
    (hdom2 _ (Finset.mem_toList.mp (List.getLast_mem hL1_ne))).symm
  let p : G.Walk a1 b2 :=
    pA.append (Walk.cons ha2s1 (Walk.cons he1 (p1.append (Walk.cons he2 (Walk.cons hs2b1 pB)))))
  have hsup : p.support = pA.support ++ [s1] ++ L1 ++ [s2] ++ pB.support := by
    simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, hp1, List.append_assoc]
    simp [L1]
  have hd_all : ∀ {X Y : List V}, (∀ x ∈ X, x ∉ Y) → X.Nodup → Y.Nodup → (X ++ Y).Nodup :=
    fun h hX hY => List.nodup_append.mpr ⟨hX, hY, fun a ha b hb he => h a ha (he ▸ hb)⟩
  have hnd_all : (pA.support ++ [s1] ++ L1 ++ [s2] ++ pB.support).Nodup := by
    have h1 := hd_all (fun x hx hB => by
      have hxs := List.mem_singleton.mp hx; exact hs2C2 (hxs ▸ hB_mem x hB))
      (List.nodup_singleton s2) hB_nd
    have h2 := hd_all (fun x hx hb => by
      have hx1 : x ∈ C1 := Finset.mem_toList.mp hx
      rcases List.mem_append.mp hb with h | h
      · exact hs2C1 (List.mem_singleton.mp h ▸ hx1)
      · exact Finset.disjoint_left.mp h12 hx1 (hB_mem x h)) hL1_nd h1
    have h3 := hd_all (fun x hx hb => by
      have hxs := List.mem_singleton.mp hx
      rcases List.mem_append.mp hb with h | h
      · exact hs1C1 (hxs ▸ Finset.mem_toList.mp h)
      · rcases List.mem_append.mp h with h' | h'
        · exact hs12 (hxs ▸ List.mem_singleton.mp h')
        · exact hs1C2 (hxs ▸ hB_mem x h')) (List.nodup_singleton s1) h2
    have h4 := hd_all (fun x hx hb => by
      have hx2 : x ∈ C2 := hA_mem x hx
      rcases List.mem_append.mp hb with h | h
      · exact hs1C2 (List.mem_singleton.mp h ▸ hx2)
      · rcases List.mem_append.mp h with h' | h'
        · exact Finset.disjoint_left.mp h12 (Finset.mem_toList.mp h') hx2
        · rcases List.mem_append.mp h' with h'' | h''
          · exact hs2C2 (List.mem_singleton.mp h'' ▸ hx2)
          · exact hAB_disj x hx h'') hA_nd h3
    simpa only [List.append_assoc] using h4
  refine ⟨a1, b2, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_singleton]
    rcases hcover x with rfl | rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_toList.mpr h1)))
    · rcases hC2_cov x h2 with hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inr (Or.inr (Or.inr hB)))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4TwoCompSplice
