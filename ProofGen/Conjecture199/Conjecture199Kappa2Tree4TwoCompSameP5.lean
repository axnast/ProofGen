import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompSame

/-!
# WOWII Conjecture 199 — A.1: Same-Side 2-Cut `P₅` Law & Clique-Path Splicing (Module #268)

Sharp follow-up to **Module #267** (`two_cut_two_comps_dichotomy`) for the surviving
case where `C1` is a clique universally adjacent to both `s1` and `s2`, and `C2` is a
disjoint closed connected component:

1. **`two_cut_two_comps_priv_adj_of_nonadj`**:
   If `¬ G.Adj s1 s2` and some `v ∈ C1` is adjacent to both `s1` and `s2`, then EVERY
   private `C2`-neighbor `a` of `s1` (`s1 ~ a, s2 ≁ a`) is adjacent to EVERY private
   `C2`-neighbor `b` of `s2` (`s2 ~ b, s1 ≁ b`) — otherwise `a — s1 — v — s2 — b` is
   an induced `P₅`, contradicting `TreeLe G 4`!
2. **`hamPath_of_clique_C1_and_C2_hamPath`**:
   Whenever `C1` is a nonempty clique universally adjacent to `s1` and `s2`, and `G[C2]`
   has a Hamiltonian path `p2` starting at a neighbor of `s1` and ending at a neighbor
   of `s2`, **`G` admits an explicit Hamiltonian path**:
   **`(clique path in C1) — s1 — p2 — s2`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompSameP5

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `¬ G.Adj s1 s2` and `v ∈ C1` is adjacent to both `s1` and `s2` (disjoint
closed components `C1, C2` under `TreeLe G 4`), every private `C2`-neighbor `a` of
`s1` is adjacent to every private `C2`-neighbor `b` of `s2`. -/
theorem two_cut_two_comps_priv_adj_of_nonadj {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 v a b : V} (hs12 : s1 ≠ s2) (hn_s1s2 : ¬ G.Adj s1 s2)
    {C1 C2 : Finset V}
    (hs1C1 : s1 ∉ C1) (hs2C1 : s2 ∉ C1)
    (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (h12 : Disjoint C1 C2)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hv : v ∈ C1) (hs1v : G.Adj s1 v) (hs2v : G.Adj s2 v)
    (ha : a ∈ C2) (hs1a : G.Adj s1 a) (hn_s2a : ¬ G.Adj s2 a)
    (hb : b ∈ C2) (hs2b : G.Adj s2 b) (hn_s1b : ¬ G.Adj s1 b) :
    G.Adj a b := by
  by_contra hnab
  have hno_va : ¬ G.Adj v a := fun hd => by
    rcases hclosed1 v hv a (Finset.disjoint_left.mp h12.symm ha) hd with h | h
    · exact hs1C2 (h ▸ ha)
    · exact hs2C2 (h ▸ ha)
  have hno_vb : ¬ G.Adj v b := fun hd => by
    rcases hclosed1 v hv b (Finset.disjoint_left.mp h12.symm hb) hd with h | h
    · exact hs1C2 (h ▸ hb)
    · exact hs2C2 (h ▸ hb)
  have hab : a ≠ b := fun h => hn_s1b (h ▸ hs1a)
  have hnd : ([a, s1, v, s2, b] : List V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hs1C2 (h ▸ ha),
             fun h => Finset.disjoint_left.mp h12 (h ▸ hv) ha,
             fun h => hs2C2 (h ▸ ha), hab⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hs1C1 (h ▸ hv), hs12, fun h => hs1C2 (h ▸ hb)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hs2C1 (h ▸ hv), fun h => Finset.disjoint_left.mp h12 hv (h ▸ hb)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => hs2C2 (h ▸ hb)
  exact no_induced_p5_of_tree_le_4 htree hs1a.symm hs1v hs2v.symm hs2b
    (fun h => hno_va h.symm) (fun h => hn_s2a h.symm) hnab hn_s1s2 hn_s1b hno_vb hnd

private lemma list_clique_walk {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (hnd : L.Nodup)
      (hclique : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b),
    ∃ (p : G.Walk (L.head hL) (L.getLast hL)), p.support = L
  | [], hL, _, _ => absurd rfl hL
  | [_], _, _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: rest, _, hnd, hclique => by
    obtain ⟨p', hp'⟩ := list_clique_walk (b :: rest) (by simp) hnd.tail
      (fun x hx y hy hxy => hclique x (by simp [hx]) y (by simp [hy]) hxy)
    have hne : a ≠ b := fun he => (List.nodup_cons.mp hnd).1 (he ▸ by simp)
    exact ⟨Walk.cons (hclique a (by simp) b (by simp) hne) p', by
      change a :: p'.support = a :: b :: rest; rw [hp']⟩

/-- If `C1` is a nonempty clique universally adjacent to `s1` (and `s2`), and `G[C2]`
has a Hamiltonian path from a neighbor `u2` of `s1` to a neighbor `v2` of `s2`, then
`G` has an **explicit Hamiltonian path**: `(clique path in C1) — s1 — p2 — s2`! -/
theorem hamPath_of_clique_C1_and_C2_hamPath {G : SimpleGraph V}
    {s1 s2 : V} (hs12 : s1 ≠ s2)
    {C1 C2 : Finset V} (hC1ne : C1.Nonempty)
    (hs1C1 : s1 ∉ C1) (hs2C1 : s2 ∉ C1)
    (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (h12 : Disjoint C1 C2)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x)
    (hcl1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → G.Adj a b)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ C2)
    {u2 v2 : ↥(C2 : Set V)} (p2_sub : (G.induce (C2 : Set V)).Walk u2 v2)
    (hp2_ham : p2_sub.IsHamiltonian)
    (hs1u2 : G.Adj s1 u2.val) (hv2s2 : G.Adj v2.val s2) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let L1 : List V := C1.toList
  have hL1_ne : L1 ≠ [] := by simp [L1, hC1ne.ne_empty]
  have hL1_nd : L1.Nodup := Finset.nodup_toList C1
  obtain ⟨p1, hp1⟩ := list_clique_walk L1 hL1_ne hL1_nd
    (fun a ha b hb hab => hcl1 a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
  let p2 : G.Walk u2.val v2.val := p2_sub.map (Embedding.induce (C2 : Set V)).toHom
  have he1 : G.Adj (L1.getLast hL1_ne) s1 :=
    (hdom1 _ (Finset.mem_toList.mp (List.getLast_mem hL1_ne))).symm
  let p : G.Walk (L1.head hL1_ne) s2 :=
    p1.append (Walk.cons he1 (Walk.cons hs1u2 (p2.append (Walk.cons hv2s2 Walk.nil))))
  have hsup : p.support = L1 ++ [s1] ++ p2.support ++ [s2] := by
    simp only [p, Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons, hp1,
               List.append_assoc]
    simp [L1]
  have hnd_p2 : p2.support.Nodup := by
    change (p2_sub.map (Embedding.induce (C2 : Set V)).toHom).support.Nodup
    rw [Walk.support_map]
    exact hp2_ham.isPath.support_nodup.map Subtype.val_injective
  have hmem_p2 : ∀ x ∈ p2.support, x ∈ C2 := fun x hx => by
    change x ∈ (p2_sub.map (Embedding.induce (C2 : Set V)).toHom).support at hx
    rw [Walk.support_map] at hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property
  have hd_all : ∀ {A B : List V}, (∀ x ∈ A, x ∉ B) → A.Nodup → B.Nodup → (A ++ B).Nodup :=
    fun h hA hB => List.nodup_append.mpr ⟨hA, hB, fun a ha b hb he => h a ha (he ▸ hb)⟩
  have hnd_all : (L1 ++ [s1] ++ p2.support ++ [s2]).Nodup := by
    have h1 := hd_all (fun x hx h2 => by
      have hxs := List.mem_singleton.mp h2; exact hs2C2 (hxs ▸ hmem_p2 x hx))
      hnd_p2 (List.nodup_singleton s2)
    have h2 := hd_all (fun x hx hb => by
      have hxs := List.mem_singleton.mp hx
      rcases List.mem_append.mp hb with h | h
      · exact hs1C2 (hxs ▸ hmem_p2 x h)
      · exact hs12 (hxs ▸ List.mem_singleton.mp h)) (List.nodup_singleton s1) h1
    have h3 := hd_all (fun x hx hb => by
      have hx1 : x ∈ C1 := Finset.mem_toList.mp hx
      rcases List.mem_append.mp hb with h | h
      · exact hs1C1 (List.mem_singleton.mp h ▸ hx1)
      · rcases List.mem_append.mp h with h' | h'
        · exact Finset.disjoint_left.mp h12 hx1 (hmem_p2 x h')
        · exact hs2C1 (List.mem_singleton.mp h' ▸ hx1)) hL1_nd h2
    simpa only [List.append_assoc] using h3
  refine ⟨L1.head hL1_ne, s2, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_singleton]
    rcases hcover x with rfl | rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (Finset.mem_toList.mpr h1)
    · right; right; left
      change x ∈ (p2_sub.map (Embedding.induce (C2 : Set V)).toHom).support
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨⟨x, h2⟩, hp2_ham.mem_support ⟨x, h2⟩, rfl⟩
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4TwoCompSameP5
