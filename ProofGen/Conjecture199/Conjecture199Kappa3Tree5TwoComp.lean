import ProofGen.Conjecture199.Conjecture199Kappa3Tree5ThreeComp

/-!
# WOWII Conjecture 199 — A.2: `(3, 2)`-Cut Structure & Splicers (Module #294)

Unconditional structural bounds and explicit Hamiltonian path splicers for
`(3, 2)`-cuts `{s1, s2, s3}` separating `G` into `2` nonempty disjoint
components `C1, C2` under `TreeLe G 5`:

1. **`three_cut_two_comps_alpha_le_three_of_dom`**:
   If `s1` dominates ALL of `C1` and hits some `c2 ∈ C2` with no edges from `C1`
   to `c2`, then **`C1` contains NO independent set of size `4`** (`α(G[C1]) ≤ 3`,
   direct `K_{1,5}` kill under `TreeLe G 5`!).
2. **`hamPath_of_three_cut_two_comps_s1_s2_s3`**:
   Explicit unconditional Hamiltonian path **`p1 — s1 — s2 — s3 — p2`** when
   `s1 ~ s2 ~ s3`, `end(p1) ~ s1`, and `s3 ~ start(p2)`!
3. **`hamPath_of_three_cut_two_comps_s1_s2_end_s3`**:
   Explicit unconditional Hamiltonian path **`s3 — p1 — s1 — s2 — p2`** when
   `s1 ~ s2`, `s3 ~ start(p1)`, `end(p1) ~ s1`, and `s2 ~ start(p2)`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5TwoComp

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa3Tree5Sep

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- If `s1` dominates ALL of `C1` and hits some `c2 ∈ C2` (no edges between `C1`
and `c2`), then `C1` contains NO independent set of size `4` under `TreeLe G 5`. -/
theorem three_cut_two_comps_no_indep4_of_dom {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {s1 c2 : V} {C1 : Finset V}
    (hs1C1 : s1 ∉ C1) (hc2C1 : c2 ∉ C1) (hs1c2_ne : s1 ≠ c2)
    (hs1c2 : G.Adj s1 c2)
    (hdom : ∀ x ∈ C1, G.Adj s1 x)
    (hno_cross : ∀ x ∈ C1, ¬ G.Adj x c2)
    {a b c d : V} (ha : a ∈ C1) (hb : b ∈ C1) (hc : c ∈ C1) (hd : d ∈ C1)
    (hnd4 : ([a, b, c, d] : List V).Nodup)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d)
    (hnbc : ¬ G.Adj b c) (hnbd : ¬ G.Adj b d) (hncd : ¬ G.Adj c d) :
    False := by
  have hnd : ([a, b, c, d, c2] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd4 ⊢
    exact ⟨⟨hnd4.1.1, hnd4.1.2.1, hnd4.1.2.2, fun h => hc2C1 (h ▸ ha)⟩,
           ⟨hnd4.2.1.1, hnd4.2.1.2, fun h => hc2C1 (h ▸ hb)⟩,
           ⟨hnd4.2.2.1, fun h => hc2C1 (h ▸ hc)⟩,
           fun h => hc2C1 (h ▸ hd), by simp⟩
  have hs_not : s1 ∉ ({a, b, c, d, c2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hs1C1 (h ▸ ha), fun h => hs1C1 (h ▸ hb),
           fun h => hs1C1 (h ▸ hc), fun h => hs1C1 (h ▸ hd), hs1c2_ne⟩
  exact no_five_sep_vertices_of_tree_le_5 htree hnd hs_not
    (hdom a ha) (hdom b hb) (hdom c hc) (hdom d hd) hs1c2
    hnab hnac hnad (hno_cross a ha)
    hnbc hnbd (hno_cross b hb)
    hncd (hno_cross c hc) (hno_cross d hd)

/-- **Explicit Hamiltonian path `p1 — s1 — s2 — s3 — p2` (Module #294).** -/
theorem hamPath_of_three_cut_two_comps_s1_s2_s3 {G : SimpleGraph V}
    {s1 s2 s3 : V} (hs12 : s1 ≠ s2) (hs13 : s1 ≠ s3) (hs23 : s2 ≠ s3)
    (he12 : G.Adj s1 s2) (he23 : G.Adj s2 s3)
    {C1 C2 : Finset V} (hd12 : Disjoint C1 C2)
    (hsn1 : s1 ∉ C1 ∧ s2 ∉ C1 ∧ s3 ∉ C1)
    (hsn2 : s1 ∉ C2 ∧ s2 ∉ C2 ∧ s3 ∉ C2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = s3 ∨ x ∈ C1 ∨ x ∈ C2)
    {a1 a2 b1 b2 : V}
    (p1 : G.Walk a1 a2) (p2 : G.Walk b1 b2)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hm2 : ∀ x ∈ p2.support, x ∈ C2)
    (hc1 : ∀ x ∈ C1, x ∈ p1.support) (hc2 : ∀ x ∈ C2, x ∈ p2.support)
    (ha2s1 : G.Adj a2 s1) (hs3b1 : G.Adj s3 b1) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let p : G.Walk a1 b2 :=
    p1.append (Walk.cons ha2s1 (Walk.cons he12 (Walk.cons he23 (Walk.cons hs3b1 p2))))
  have hsup : p.support = p1.support ++ [s1, s2, s3] ++ p2.support := by
    simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, s2, s3] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [hs12, hs13],
      List.nodup_cons.mpr ⟨by simp [hs23], List.nodup_singleton s3⟩⟩
  have hnd_all : (p1.support ++ [s1, s2, s3] ++ p2.support).Nodup := by
    have h1 := hd_all (fun x hx h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hsn2.1 (hm2 _ h2)
      · exact hsn2.2.1 (hm2 _ h2)
      · exact hsn2.2.2 (hm2 _ h2)) hnd_mid hnd2
    have h2 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hm | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact hsn1.1 hx1
        · exact hsn1.2.1 hx1
        · exact hsn1.2.2 hx1
      · exact Finset.disjoint_left.mp hd12 hx1 (hm2 x h2)) hnd1 h1
    simpa only [List.append_assoc] using h2
  refine ⟨a1, b2, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton]
    rcases hcover x with rfl | rfl | rfl | h1 | h2 <;> simp [*, hc1, hc2]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Explicit Hamiltonian path `s3 — p1 — s1 — s2 — p2` (Module #294).** -/
theorem hamPath_of_three_cut_two_comps_s3_p1_s1_s2_p2 {G : SimpleGraph V}
    {s1 s2 s3 : V} (hs12 : s1 ≠ s2) (hs13 : s1 ≠ s3) (hs23 : s2 ≠ s3)
    (he12 : G.Adj s1 s2)
    {C1 C2 : Finset V} (hd12 : Disjoint C1 C2)
    (hsn1 : s1 ∉ C1 ∧ s2 ∉ C1 ∧ s3 ∉ C1)
    (hsn2 : s1 ∉ C2 ∧ s2 ∉ C2 ∧ s3 ∉ C2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = s3 ∨ x ∈ C1 ∨ x ∈ C2)
    {a1 a2 b1 b2 : V}
    (p1 : G.Walk a1 a2) (p2 : G.Walk b1 b2)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hm2 : ∀ x ∈ p2.support, x ∈ C2)
    (hc1 : ∀ x ∈ C1, x ∈ p1.support) (hc2 : ∀ x ∈ C2, x ∈ p2.support)
    (hs3a1 : G.Adj s3 a1) (ha2s1 : G.Adj a2 s1) (hs2b1 : G.Adj s2 b1) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let p : G.Walk s3 b2 :=
    Walk.cons hs3a1 (p1.append (Walk.cons ha2s1 (Walk.cons he12 (Walk.cons hs2b1 p2))))
  have hsup : p.support = [s3] ++ p1.support ++ [s1, s2] ++ p2.support := by
    simp only [p, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd_all : ([s3] ++ p1.support ++ [s1, s2] ++ p2.support).Nodup := by
    have h1 := hd_all (fun x hx h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hsn2.1 (hm2 _ h2)
      · exact hsn2.2.1 (hm2 _ h2))
      (List.nodup_cons.mpr ⟨by simp [hs12], List.nodup_singleton s2⟩) hnd2
    have h2 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hm | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact hsn1.1 hx1
        · exact hsn1.2.1 hx1
      · exact Finset.disjoint_left.mp hd12 hx1 (hm2 x h2)) hnd1 h1
    have h3 := hd_all (fun x hx h => by
      have hs : x = s3 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with h1 | h
      · exact hsn1.2.2 (hm1 _ h1)
      · rcases List.mem_append.mp h with hm | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> [exact hs13 rfl; exact hs23 rfl]
        · exact hsn2.2.2 (hm2 _ h2)) (List.nodup_singleton s3) h2
    simpa only [List.append_assoc] using h3
  refine ⟨s3, b2, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton]
    rcases hcover x with rfl | rfl | rfl | h1 | h2 <;> simp [*, hc1, hc2]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa3Tree5TwoComp
