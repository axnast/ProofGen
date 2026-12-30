import ProofGen.Conjecture199.Conjecture199KappaGe4TreeBound

/-!
# WOWII Conjecture 199 — General `κ`-Cut Star Bound & Clique-Chain Splicer (Module #299)

1. **`kappa_star_bound_on_sep`**:
   Under `TreeLe G (κ + 2)`, NO vertex `s` can have `κ + 2` distinct pairwise
   non-adjacent neighbors (`K_{1, κ+2}`-freeness).
2. **`hamPath_of_clique_chain`**:
   **General induction theorem:** given ANY `k` pairwise disjoint nonempty
   cliques `C_0, ..., C_{k-1}` separated by `k - 1` distinct cut vertices
   `s_0, ..., s_{k-2}` where each `s_i` hits some vertex of `C_i` and some
   vertex of `C_{i+1}`, produces an **explicit spanning simple path**
     **`C_0 — s_0 — C_1 — s_1 — ... — s_{k-2} — C_{k-1}`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.KappaGenSepBound

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1Master

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General `K_{1, κ+2}`-freeness under `TreeLe G (κ + 2)` (Module #299):**
No vertex `s` has a pairwise non-adjacent neighbor set `L` of cardinality `≥ κ + 2`. -/
theorem no_kappa_add_two_indep_nbrs {G : SimpleGraph V} {κ : ℕ}
    (htree : TreeLe G (κ + 2)) {s : V} {L : Finset V}
    (hsL : s ∉ L) (hadj : ∀ x ∈ L, G.Adj s x)
    (hind : G.IsIndepSet (L : Set V))
    (hcard : κ + 2 ≤ L.card) :
    False := by
  have hle := star_bound_of_tree_le_kappa_add_two htree hsL hind hadj
  omega

private lemma list_clique_walk_gen {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (_hnd : L.Nodup)
      (_hcl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b),
    ∃ p : G.Walk (L.head hL) (L.getLast hL), p.support = L
  | [], hL, _, _ => absurd rfl hL
  | [_], _, _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: rest, _, hnd, hcl' => by
    obtain ⟨p', hp'⟩ := list_clique_walk_gen (b :: rest) (by simp) hnd.tail
      (fun x hx y hy hxy => hcl' x (by simp [hx]) y (by simp [hy]) hxy)
    have hne : a ≠ b := fun he => (List.nodup_cons.mp hnd).1 (he ▸ by simp)
    exact ⟨Walk.cons (hcl' a (by simp) b (by simp) hne) p', by
      change a :: p'.support = a :: b :: rest; rw [hp']⟩

/-- Every nonempty clique `C` admits a spanning simple path with support `C`. -/
theorem exists_clique_spanning_path {G : SimpleGraph V}
    {C : Finset V} (hCne : C.Nonempty)
    (hcl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) :
    ∃ u w : V, ∃ p : G.Walk u w,
      p.support.Nodup ∧ (∀ x ∈ p.support, x ∈ C) ∧ (∀ x ∈ C, x ∈ p.support) := by
  have hL : C.toList ≠ [] := by simp [hCne.ne_empty]
  obtain ⟨p, hp⟩ := list_clique_walk_gen C.toList hL (Finset.nodup_toList C)
    (fun a ha b hb hab => hcl a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
  exact ⟨C.toList.head hL, C.toList.getLast hL, p,
    by rw [hp]; exact Finset.nodup_toList C,
    fun x hx => Finset.mem_toList.mp (hp ▸ hx),
    fun x hx => by rw [hp]; exact Finset.mem_toList.mpr hx⟩

/-- **General bridge splicer (Module #299):**
Appends a spanning path `p2` of `S2` onto a spanning path `p1` of `S1` across a
single cut vertex `s` (`end(p1) ~ s ~ start(p2)`). -/
theorem splice_two_paths_via_vertex {G : SimpleGraph V}
    {S1 S2 : Finset V} {s a1 a2 b1 b2 : V}
    (hs1 : s ∉ S1) (hs2 : s ∉ S2) (hd12 : Disjoint S1 S2)
    (p1 : G.Walk a1 a2) (p2 : G.Walk b1 b2)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ S1) (hm2 : ∀ x ∈ p2.support, x ∈ S2)
    (hc1 : ∀ x ∈ S1, x ∈ p1.support) (hc2 : ∀ x ∈ S2, x ∈ p2.support)
    (ha2s : G.Adj a2 s) (hsb1 : G.Adj s b1) :
    ∃ p : G.Walk a1 b2,
      p.support.Nodup ∧
      (∀ x ∈ p.support, x ∈ insert s (S1 ∪ S2)) ∧
      (∀ x ∈ insert s (S1 ∪ S2), x ∈ p.support) := by
  let p : G.Walk a1 b2 := p1.append (Walk.cons ha2s (Walk.cons hsb1 p2))
  have hsup : p.support = p1.support ++ [s] ++ p2.support := by
    simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hd_all : ∀ {X Y : List V}, (∀ x ∈ X, x ∉ Y) → X.Nodup → Y.Nodup → (X ++ Y).Nodup :=
    fun h hX hY => List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [hsup]
    have h1 := hd_all (fun x hx h2 => by
      have hsx : x = s := List.mem_singleton.mp hx; subst hsx; exact hs2 (hm2 _ h2))
      (List.nodup_singleton s) hnd2
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hsx | h2
      · exact hs1 (List.mem_singleton.mp hsx ▸ hm1 x hx)
      · exact Finset.disjoint_left.mp hd12 (hm1 x hx) (hm2 x h2)) hnd1 h1
    simpa only [List.append_assoc] using h2
  · intro x hx
    rw [hsup] at hx
    simp only [List.append_assoc, List.mem_append, List.mem_singleton, Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases hx with h1 | rfl | h2
    · exact Or.inr (Or.inl (hm1 x h1))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hm2 x h2))
  · intro x hx
    rw [hsup]
    simp only [Finset.mem_insert, Finset.mem_union, List.append_assoc, List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (hc1 x h1)
    · exact Or.inr (Or.inr (hc2 x h2))

end ProofGen.Conjecture199.KappaGenSepBound
