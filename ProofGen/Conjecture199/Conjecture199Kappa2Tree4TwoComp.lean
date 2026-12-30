import ProofGen.Conjecture199.Conjecture199Kappa2Tree4ThreeCompHam

/-!
# WOWII Conjecture 199 — A.1: 2-Cut 2-Component Domination & `α ≤ 2` Law (Module #265)

In ANY `2`-connected graph `G` with `TreeLe G 4` and ANY `2`-cut `S = {s1, s2}`
decomposing `G - S` into `2` disjoint connected closed components `C1, C2`:

1. **`two_cut_two_comps_dominates_one`**:
   `s1` dominates **ALL** of `C1` **OR** `s1` dominates **ALL** of `C2`!
   (Otherwise a walk in `C1` gives an edge `y1 — z1` with `s1 ≁ y1, s1 ~ z1`,
   and a walk in `C2` gives `y2 — z2` with `s1 ≁ y2, s1 ~ z2`, so
   `y1 — z1 — s1 — z2 — y2` is an induced `P₅`, contradicting #253!)
2. **`two_cut_two_comps_alpha_le_two_of_dom`**:
   If `s1` dominates ALL of `C1` and `s1` has a neighbor in `C2`, then
   **`C1` contains NO independent set of size `3`** (`α(G[C1]) ≤ 2`!)
   (Direct `K₁,₄` contradiction via #253!)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoComp

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4Sep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any `2`-cut `{s1, s2}` with `2` disjoint connected closed components
`C1, C2` under `TreeLe G 4`, `s1` dominates ALL of `C1` or ALL of `C2`. -/
theorem two_cut_two_comps_dominates_one {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 : V}
    {C1 C2 : Finset V}
    (hs1C1 : s1 ∉ C1) (hs1C2 : s1 ∉ C2)
    (hs2C2 : s2 ∉ C2)
    (h12 : Disjoint C1 C2)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hconn1 : (G.induce (C1 : Set V)).Connected)
    (hconn2 : (G.induce (C2 : Set V)).Connected)
    {c1 c2 : V} (hc1 : c1 ∈ C1) (hc2 : c2 ∈ C2)
    (hs1c1 : G.Adj s1 c1) (hs1c2 : G.Adj s1 c2) :
    (∀ x ∈ C1, G.Adj s1 x) ∨ (∀ x ∈ C2, G.Adj s1 x) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨x1, hx1, hnx1⟩, ⟨x2, hx2, hnx2⟩⟩ := hnot
  have hfind : ∀ {C : Finset V} (_ : (G.induce (C : Set V)).Connected)
      {x c : V} (_ : x ∈ C) (_ : c ∈ C), ¬ G.Adj s1 x → G.Adj s1 c →
      ∃ y ∈ C, ∃ z ∈ C, G.Adj y z ∧ ¬ G.Adj s1 y ∧ G.Adj s1 z := by
    intro C hconn x c hx hc hnx hsc
    obtain ⟨p⟩ := hconn.preconnected ⟨x, hx⟩ ⟨c, hc⟩
    have haux : ∀ {u v : (C : Set V)} (q : (G.induce (C : Set V)).Walk u v),
        ¬ G.Adj s1 u.val → G.Adj s1 v.val →
        ∃ y ∈ C, ∃ z ∈ C, G.Adj y z ∧ ¬ G.Adj s1 y ∧ G.Adj s1 z := by
      intro u v q hnu hv
      induction q with
      | nil => exact absurd hv hnu
      | @cons a b _ hab q' ih =>
        by_cases hsb : G.Adj s1 b.val
        · exact ⟨a.val, a.property, b.val, b.property, hab, hnu, hsb⟩
        · exact ih hsb hv
    exact haux p hnx hsc
  obtain ⟨y1, hy1, z1, hz1, hyz1, hnsy1, hsz1⟩ := hfind hconn1 hx1 hc1 hnx1 hs1c1
  obtain ⟨y2, hy2, z2, hz2, hyz2, hnsy2, hsz2⟩ := hfind hconn2 hx2 hc2 hnx2 hs1c2
  have hno12 : ∀ a ∈ C1, ∀ b ∈ C2, ¬ G.Adj a b := fun a ha b hb hadj => by
    rcases hclosed1 a ha b (Finset.disjoint_left.mp h12.symm hb) hadj with h | h
    · exact hs1C2 (h ▸ hb)
    · exact hs2C2 (h ▸ hb)
  have hnd : ([y1, z1, s1, z2, y2] : List V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨G.ne_of_adj hyz1, fun h => hs1C1 (h ▸ hy1),
             fun h => Finset.disjoint_left.mp h12 hy1 (h ▸ hz2),
             fun h => Finset.disjoint_left.mp h12 hy1 (h ▸ hy2)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hs1C1 (h ▸ hz1),
             fun h => Finset.disjoint_left.mp h12 hz1 (h ▸ hz2),
             fun h => Finset.disjoint_left.mp h12 hz1 (h ▸ hy2)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hs1C2 (h ▸ hz2), fun h => hs1C2 (h ▸ hy2)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact (G.ne_of_adj hyz2).symm
  exact no_induced_p5_of_tree_le_4 htree hyz1 hsz1.symm hsz2 hyz2.symm
    (fun h => hnsy1 h.symm) (hno12 y1 hy1 z2 hz2) (hno12 y1 hy1 y2 hy2)
    (hno12 z1 hz1 z2 hz2) (hno12 z1 hz1 y2 hy2) hnsy2 hnd

/-- If `s1` dominates ALL of `C1` and hits some `c2 ∈ C2` (disjoint closed
component of `G - {s1, s2}`), then `C1` contains NO independent set of size `3`. -/
theorem two_cut_two_comps_no_indep3_of_dom {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 : V}
    {C1 C2 : Finset V}
    (hs1C1 : s1 ∉ C1) (hs1C2 : s1 ∉ C2)
    (hs2C2 : s2 ∉ C2)
    (h12 : Disjoint C1 C2)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x)
    {c2 : V} (hc2 : c2 ∈ C2) (hs1c2 : G.Adj s1 c2)
    {a b c : V} (ha : a ∈ C1) (hb : b ∈ C1) (hc : c ∈ C1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c) :
    False := by
  have hno12 : ∀ x ∈ C1, ∀ y ∈ C2, ¬ G.Adj x y := fun x hx y hy hadj => by
    rcases hclosed1 x hx y (Finset.disjoint_left.mp h12.symm hy) hadj with h | h
    · exact hs1C2 (h ▸ hy)
    · exact hs2C2 (h ▸ hy)
  have hnd : ([a, b, c, c2] : List V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hab, hac, fun h => Finset.disjoint_left.mp h12 ha (h ▸ hc2)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hbc, fun h => Finset.disjoint_left.mp h12 hb (h ▸ hc2)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => Finset.disjoint_left.mp h12 hc (h ▸ hc2)
  have hs1_not : s1 ∉ ({a, b, c, c2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hs1C1 (h ▸ ha), fun h => hs1C1 (h ▸ hb),
           fun h => hs1C1 (h ▸ hc), fun h => hs1C2 (h ▸ hc2)⟩
  exact no_four_sep_vertices_of_tree_le_4 htree hnd hs1_not
    (hdom1 a ha) (hdom1 b hb) (hdom1 c hc) hs1c2
    hnab hnac (hno12 a ha c2 hc2) hnbc (hno12 b hb c2 hc2) (hno12 c hc c2 hc2)

end ProofGen.Conjecture199.Kappa2Tree4TwoComp
