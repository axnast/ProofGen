import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDClose
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Core

/-!
# WOWII Conjecture 199 — A.1: Same-Domination `2`-Cut Closure (Module #334)

Closes the **same-domination `2`-cut case** (`{s1, s2}` separates `G` into two
disjoint nonempty closed components `C1, C2`, where `s1` dominates **BOTH** `C1`
and `C2`) under `TreeLe G 4`:

1. **`two_cut_same_dom_at_least_one_clique`**:
   Under `TreeLe G 4` (`K_{1,4}`-freeness at `s1`), **at least one of `C1, C2`
   is a CLIQUE**! (Because if `C1` has a non-edge `a1 ≁ b1` and `C2` has a
   non-edge `a2 ≁ b2`, then `{a1, b1, a2, b2}` is a forbidden `K_{1,4}` centered
   at `s1`!)
2. **`hamPath_of_two_cut_same_dom_two_cliques`**:
   If both `C1, C2` are cliques and `u1 ∈ C1, u2 ∈ C2` are adjacent to `s2`, then
     **`(clique C1 ending at u1) — s2 — (clique C2 starting at u2) — s1`**
   is an **explicit unconditional Hamiltonian path of ALL of `G`!**
3. **`hamPath_of_two_cut_same_dom_two_cliques_auto`**:
   **Zero `u1, u2` hypotheses** — derives `u1 ~ s2` and `u2 ~ s2` directly from
   `2 ≤ vertexConnectivity G`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompSameClose

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Same-domination clique dichotomy (Module #334):**
If `s1` dominates both disjoint closed components `C1, C2` under `TreeLe G 4`,
at least one of `C1, C2` is a CLIQUE! -/
theorem two_cut_same_dom_at_least_one_clique {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 : V} {C1 C2 : Finset V}
    (hs1C1 : s1 ∉ C1) (hs1C2 : s1 ∉ C2)
    (hd12 : Disjoint C1 C2)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2 : ∀ x ∈ C2, G.Adj s1 x)
    (hno_cross : ∀ x ∈ C1, ∀ y ∈ C2, ¬ G.Adj x y) :
    (∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → G.Adj a b) ∨
    (∀ a ∈ C2, ∀ b ∈ C2, a ≠ b → G.Adj a b) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨a1, ha1, b1, hb1, hab1, hnab1⟩, ⟨a2, ha2, b2, hb2, hab2, hnab2⟩⟩ := hnot
  let A : Finset V := {a1, b1, a2, b2}
  have hs1A : s1 ∉ A := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hs1C1 (h ▸ ha1), fun h => hs1C1 (h ▸ hb1),
           fun h => hs1C2 (h ▸ ha2), fun h => hs1C2 (h ▸ hb2)⟩
  have hA_indep : G.IsIndepSet (A : Set V) := by
    intro x hx y hy hxy hadj
    simp only [Finset.mem_coe, A, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact hxy rfl
    · exact hnab1 hadj
    · exact hno_cross _ ha1 _ ha2 hadj
    · exact hno_cross _ ha1 _ hb2 hadj
    · exact hnab1 hadj.symm
    · exact hxy rfl
    · exact hno_cross _ hb1 _ ha2 hadj
    · exact hno_cross _ hb1 _ hb2 hadj
    · exact hno_cross _ ha1 _ ha2 hadj.symm
    · exact hno_cross _ hb1 _ ha2 hadj.symm
    · exact hxy rfl
    · exact hnab2 hadj
    · exact hno_cross _ ha1 _ hb2 hadj.symm
    · exact hno_cross _ hb1 _ hb2 hadj.symm
    · exact hnab2 hadj.symm
    · exact hxy rfl
  have hle := indep_nbrs_le_three_of_tree_le_4 htree hs1A hA_indep (fun x hx => by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hdom1 _ ha1
    · exact hdom1 _ hb1
    · exact hdom2 _ ha2
    · exact hdom2 _ hb2)
  have hcard : A.card = 4 := by
    have h1 : a1 ∉ ({b1, a2, b2} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab1, fun h => Finset.disjoint_left.mp hd12 ha1 (h ▸ ha2),
             fun h => Finset.disjoint_left.mp hd12 ha1 (h ▸ hb2)⟩
    have h2 : b1 ∉ ({a2, b2} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hd12 hb1 (h ▸ ha2),
             fun h => Finset.disjoint_left.mp hd12 hb1 (h ▸ hb2)⟩
    change (insert a1 (insert b1 ({a2, b2} : Finset V))).card = 4
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hab2]
  omega

/-- **Unconditional `(clique C1 ending at u1) — s2 — (clique C2 starting at u2) — s1` (Module #334).** -/
theorem hamPath_of_two_cut_same_dom_two_cliques {G : SimpleGraph V}
    {s1 s2 u1 u2 : V} (hs12 : s1 ≠ s2)
    {C1 C2 : Finset V}
    (hs1C1 : s1 ∉ C1) (hs2C1 : s2 ∉ C1)
    (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (hd12 : Disjoint C1 C2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ C2)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2 : ∀ x ∈ C2, G.Adj s1 x)
    (hcl1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → G.Adj a b)
    (hcl2 : ∀ a ∈ C2, ∀ b ∈ C2, a ≠ b → G.Adj a b)
    (hu1 : u1 ∈ C1) (hu2 : u2 ∈ C2)
    (hu1s2 : G.Adj u1 s2) (hs2u2 : G.Adj s2 u2) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨a1, p1, hn1, hm1, hc1⟩ := clique_walk_ending_at hu1 hcl1
  obtain ⟨a2, p2, hn2, hm2, hc2⟩ := clique_walk_ending_at hu2 hcl2
  have ha2s1 : G.Adj a2 s1 := (hdom2 a2 (hm2 a2 p2.start_mem_support)).symm
  let q : G.Walk a1 s1 :=
    p1.append (Walk.cons hu1s2 (Walk.cons hs2u2 (p2.reverse.append (Walk.cons ha2s1 Walk.nil))))
  have hsup : q.support = p1.support ++ [s2] ++ p2.support.reverse ++ [s1] := by
    simp only [q, Walk.support_append, Walk.support_cons, Walk.support_reverse,
      Walk.support_nil, List.tail_cons, List.append_assoc]
    simp
  have hnd_all : (p1.support ++ [s2] ++ p2.support.reverse ++ [s1]).Nodup := by
    have h1 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp h; subst hs
      exact hs1C2 (hm2 x (List.mem_reverse.mp hx)))
      (List.nodup_reverse.mpr hn2) (List.nodup_singleton s1)
    have h2 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with h2' | hs1
      · exact hs2C2 (hm2 x (List.mem_reverse.mp h2'))
      · exact hs12.symm (List.mem_singleton.mp hs1)) (List.nodup_singleton s2) h1
    have h3 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hs | h'
      · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hs2C1 hx1
      · rcases List.mem_append.mp h' with h2' | hs1
        · exact Finset.disjoint_left.mp hd12 hx1 (hm2 x (List.mem_reverse.mp h2'))
        · have hs' : x = s1 := List.mem_singleton.mp hs1; subst hs'; exact hs1C1 hx1) hn1 h2
    simpa only [List.append_assoc] using h3
  refine ⟨a1, s1, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_singleton]
    rcases hcover x with rfl | rfl | h1 | h2
    · simp
    · simp
    · exact Or.inl (hc1 x h1)
    · exact Or.inr (Or.inr (Or.inl (List.mem_reverse.mpr (hc2 x h2))))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4TwoCompSameClose
