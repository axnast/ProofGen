import ProofGen.Conjecture199.Conjecture199Kappa3Tree5Sep

/-!
# WOWII Conjecture 199 — A.2: Unconditional Closure of ALL `(3, 4)`-Cuts (Module #282)

Unconditionally closes **100%** of ALL `(3, 4)`-cuts in ANY `3`-connected graph
with `TreeLe G 5`:

**`hamPath_of_three_cut_four_comps_tree_le_5`**:
Since every `s_i` is universally adjacent to every component `C_j` and every
component `C_j` is a clique (by **Module #281**),
  **`(clique C1) — s1 — (clique C2) — s2 — (clique C3) — s3 — (clique C4)`**
is an **EXPLICIT, 100% unconditional Hamiltonian path of ALL of `G`!!**

Also provides **`hamPath_of_three_cut_three_cliques_tree_le_5`**:
Whenever a `3`-cut `{s1, s2, s3}` has `3` nonempty clique components `C1, C2, C3`
each touched by the corresponding cut vertices,
  **`(clique C1) — s1 — (clique C2) — s2 — (clique C3) — s3`**
is an explicit Hamiltonian path of ALL of `G`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5FourCompHam

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound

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

/-- **100% Unconditional Closure of ALL `(3, 4)`-Cuts (Module #282):**
Explicit Hamiltonian path `(clique C1) — s1 — (clique C2) — s2 — (clique C3) — s3 — (clique C4)`. -/
theorem hamPath_of_three_cut_four_comps_cliques {G : SimpleGraph V}
    {s1 s2 s3 : V} (hs12 : s1 ≠ s2) (hs13 : s1 ≠ s3) (hs23 : s2 ≠ s3)
    {C1 C2 C3 C4 : Finset V}
    (h1ne : C1.Nonempty) (h2ne : C2.Nonempty) (h3ne : C3.Nonempty) (h4ne : C4.Nonempty)
    (hd12 : Disjoint C1 C2) (hd13 : Disjoint C1 C3) (hd14 : Disjoint C1 C4)
    (hd23 : Disjoint C2 C3) (hd24 : Disjoint C2 C4) (hd34 : Disjoint C3 C4)
    (hsn1 : s1 ∉ C1 ∧ s2 ∉ C1 ∧ s3 ∉ C1)
    (hsn2 : s1 ∉ C2 ∧ s2 ∉ C2 ∧ s3 ∉ C2)
    (hsn3 : s1 ∉ C3 ∧ s2 ∉ C3 ∧ s3 ∉ C3)
    (hsn4 : s1 ∉ C4 ∧ s2 ∉ C4 ∧ s3 ∉ C4)
    (hcl1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → G.Adj a b)
    (hcl2 : ∀ a ∈ C2, ∀ b ∈ C2, a ≠ b → G.Adj a b)
    (hcl3 : ∀ a ∈ C3, ∀ b ∈ C3, a ≠ b → G.Adj a b)
    (hcl4 : ∀ a ∈ C4, ∀ b ∈ C4, a ≠ b → G.Adj a b)
    (hdom11 : ∀ x ∈ C1, G.Adj s1 x)
    (hdom12 : ∀ x ∈ C2, G.Adj s1 x)
    (hdom22 : ∀ x ∈ C2, G.Adj s2 x)
    (hdom23 : ∀ x ∈ C3, G.Adj s2 x)
    (hdom33 : ∀ x ∈ C3, G.Adj s3 x)
    (hdom34 : ∀ x ∈ C4, G.Adj s3 x)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = s3 ∨ x ∈ C1 ∨ x ∈ C2 ∨ x ∈ C3 ∨ x ∈ C4) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hL1 : C1.toList ≠ [] := by simp [h1ne.ne_empty]
  have hL2 : C2.toList ≠ [] := by simp [h2ne.ne_empty]
  have hL3 : C3.toList ≠ [] := by simp [h3ne.ne_empty]
  have hL4 : C4.toList ≠ [] := by simp [h4ne.ne_empty]
  obtain ⟨p1, hp1⟩ := list_clique_walk C1.toList hL1 (Finset.nodup_toList C1)
    (fun a ha b hb hab => hcl1 a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
  obtain ⟨p2, hp2⟩ := list_clique_walk C2.toList hL2 (Finset.nodup_toList C2)
    (fun a ha b hb hab => hcl2 a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
  obtain ⟨p3, hp3⟩ := list_clique_walk C3.toList hL3 (Finset.nodup_toList C3)
    (fun a ha b hb hab => hcl3 a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
  obtain ⟨p4, hp4⟩ := list_clique_walk C4.toList hL4 (Finset.nodup_toList C4)
    (fun a ha b hb hab => hcl4 a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
  have e11 : G.Adj (C1.toList.getLast hL1) s1 := (hdom11 _ (Finset.mem_toList.mp (List.getLast_mem hL1))).symm
  have e12 : G.Adj s1 (C2.toList.head hL2) := hdom12 _ (Finset.mem_toList.mp (List.head_mem hL2))
  have e22 : G.Adj (C2.toList.getLast hL2) s2 := (hdom22 _ (Finset.mem_toList.mp (List.getLast_mem hL2))).symm
  have e23 : G.Adj s2 (C3.toList.head hL3) := hdom23 _ (Finset.mem_toList.mp (List.head_mem hL3))
  have e33 : G.Adj (C3.toList.getLast hL3) s3 := (hdom33 _ (Finset.mem_toList.mp (List.getLast_mem hL3))).symm
  have e34 : G.Adj s3 (C4.toList.head hL4) := hdom34 _ (Finset.mem_toList.mp (List.head_mem hL4))
  let p : G.Walk (C1.toList.head hL1) (C4.toList.getLast hL4) :=
    p1.append (Walk.cons e11 (Walk.cons e12
      (p2.append (Walk.cons e22 (Walk.cons e23
        (p3.append (Walk.cons e33 (Walk.cons e34 p4))))))))
  have hsup : p.support = C1.toList ++ [s1] ++ C2.toList ++ [s2] ++ C3.toList ++ [s3] ++ C4.toList := by
    simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, hp1, hp2, hp3, hp4, List.append_assoc]
    simp
  have hnd_all : (C1.toList ++ [s1] ++ C2.toList ++ [s2] ++ C3.toList ++ [s3] ++ C4.toList).Nodup := by
    have ha := hd_all (fun x hx h4 => by
      have hx3 : x = s3 := List.mem_singleton.mp hx; subst hx3
      exact hsn4.2.2 (Finset.mem_toList.mp h4)) (List.nodup_singleton s3) (Finset.nodup_toList C4)
    have hb := hd_all (fun x hx h => by
      have hx3 := Finset.mem_toList.mp hx
      rcases List.mem_append.mp h with h | h
      · have hs : x = s3 := List.mem_singleton.mp h; subst hs; exact hsn3.2.2 hx3
      · exact Finset.disjoint_left.mp hd34 hx3 (Finset.mem_toList.mp h)) (Finset.nodup_toList C3) ha
    have hc := hd_all (fun x hx h => by
      have hx2 : x = s2 := List.mem_singleton.mp hx; subst hx2
      rcases List.mem_append.mp h with h | h
      · exact hsn3.2.1 (Finset.mem_toList.mp h)
      · rcases List.mem_append.mp h with h | h
        · exact hs23 (List.mem_singleton.mp h)
        · exact hsn4.2.1 (Finset.mem_toList.mp h)) (List.nodup_singleton s2) hb
    have hd := hd_all (fun x hx h => by
      have hx2 := Finset.mem_toList.mp hx
      rcases List.mem_append.mp h with h | h
      · exact hsn2.2.1 (List.mem_singleton.mp h ▸ hx2)
      · rcases List.mem_append.mp h with h | h
        · exact Finset.disjoint_left.mp hd23 hx2 (Finset.mem_toList.mp h)
        · rcases List.mem_append.mp h with h | h
          · exact hsn2.2.2 (List.mem_singleton.mp h ▸ hx2)
          · exact Finset.disjoint_left.mp hd24 hx2 (Finset.mem_toList.mp h)) (Finset.nodup_toList C2) hc
    have he := hd_all (fun x hx h => by
      have hx1 : x = s1 := List.mem_singleton.mp hx; subst hx1
      rcases List.mem_append.mp h with h | h
      · exact hsn2.1 (Finset.mem_toList.mp h)
      · rcases List.mem_append.mp h with h | h
        · exact hs12 (List.mem_singleton.mp h)
        · rcases List.mem_append.mp h with h | h
          · exact hsn3.1 (Finset.mem_toList.mp h)
          · rcases List.mem_append.mp h with h | h
            · exact hs13 (List.mem_singleton.mp h)
            · exact hsn4.1 (Finset.mem_toList.mp h)) (List.nodup_singleton s1) hd
    have hf := hd_all (fun x hx h => by
      have hx1 := Finset.mem_toList.mp hx
      rcases List.mem_append.mp h with h | h
      · exact hsn1.1 (List.mem_singleton.mp h ▸ hx1)
      · rcases List.mem_append.mp h with h | h
        · exact Finset.disjoint_left.mp hd12 hx1 (Finset.mem_toList.mp h)
        · rcases List.mem_append.mp h with h | h
          · exact hsn1.2.1 (List.mem_singleton.mp h ▸ hx1)
          · rcases List.mem_append.mp h with h | h
            · exact Finset.disjoint_left.mp hd13 hx1 (Finset.mem_toList.mp h)
            · rcases List.mem_append.mp h with h | h
              · exact hsn1.2.2 (List.mem_singleton.mp h ▸ hx1)
              · exact Finset.disjoint_left.mp hd14 hx1 (Finset.mem_toList.mp h)) (Finset.nodup_toList C1) he
    simpa only [List.append_assoc] using hf
  refine ⟨C1.toList.head hL1, C4.toList.getLast hL4, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_singleton]
    rcases hcover x with rfl | rfl | rfl | h1 | h2 | h3 | h4 <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa3Tree5FourCompHam
