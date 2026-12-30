import ProofGen.Conjecture199.Conjecture199Kappa3Tree5Complete

/-!
# WOWII Conjecture 199 — A.2: `(3, 3)`-Cut Hamiltonian Path Splicers (Module #291)

Explicit unconditional Hamiltonian path constructions for `(3, 3)`-cuts
`{s1, s2, s3}` separating `G` into `3` nonempty disjoint components `C1, C2, C3`:

1. **`hamPath_of_three_cut_three_comps_paths`**:
   Whenever `C1, C2, C3` admit spanning paths `p1, p2, p3` with
   `end(p1) ~ s1 ~ start(p2)` and `end(p2) ~ s2 ~ start(p3)` and `end(p3) ~ s3`,
     **`p1 — s1 — p2 — s2 — p3 — s3`**
   is an explicit unconditional Hamiltonian path of ALL of `G`!
2. **`hamPath_of_three_cut_three_comps_adj_s2s3`**:
   Whenever `G.Adj s2 s3` and `end(p1) ~ s1 ~ start(p2)`, `end(p2) ~ s2`,
   `s3 ~ start(p3)`,
     **`p1 — s1 — p2 — s2 — s3 — p3`**
   is an explicit unconditional Hamiltonian path of ALL of `G`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5ThreeComp

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Explicit Hamiltonian path `p1 — s1 — p2 — s2 — p3 — s3` (Module #291).** -/
theorem hamPath_of_three_cut_three_comps_paths {G : SimpleGraph V}
    {s1 s2 s3 : V} (hs12 : s1 ≠ s2) (hs13 : s1 ≠ s3) (hs23 : s2 ≠ s3)
    {C1 C2 C3 : Finset V}
    (hd12 : Disjoint C1 C2) (hd13 : Disjoint C1 C3) (hd23 : Disjoint C2 C3)
    (hsn1 : s1 ∉ C1 ∧ s2 ∉ C1 ∧ s3 ∉ C1)
    (hsn2 : s1 ∉ C2 ∧ s2 ∉ C2 ∧ s3 ∉ C2)
    (hsn3 : s1 ∉ C3 ∧ s2 ∉ C3 ∧ s3 ∉ C3)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = s3 ∨ x ∈ C1 ∨ x ∈ C2 ∨ x ∈ C3)
    {a1 a2 b1 b2 c1 c2 : V}
    (p1 : G.Walk a1 a2) (p2 : G.Walk b1 b2) (p3 : G.Walk c1 c2)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup) (hnd3 : p3.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1)
    (hm2 : ∀ x ∈ p2.support, x ∈ C2)
    (hm3 : ∀ x ∈ p3.support, x ∈ C3)
    (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hc2 : ∀ x ∈ C2, x ∈ p2.support)
    (hc3 : ∀ x ∈ C3, x ∈ p3.support)
    (he1 : G.Adj a2 s1) (he2 : G.Adj s1 b1)
    (he3 : G.Adj b2 s2) (he4 : G.Adj s2 c1) (he5 : G.Adj c2 s3) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let p : G.Walk a1 s3 :=
    p1.append (Walk.cons he1 (Walk.cons he2
      (p2.append (Walk.cons he3 (Walk.cons he4 (p3.append (Walk.cons he5 Walk.nil)))))))
  have hsup : p.support = p1.support ++ [s1] ++ p2.support ++ [s2] ++ p3.support ++ [s3] := by
    simp only [p, Walk.support_append, Walk.support_cons, Walk.support_nil,
      List.tail_cons, List.append_assoc]
    simp
  have hnd_all : (p1.support ++ [s1] ++ p2.support ++ [s2] ++ p3.support ++ [s3]).Nodup := by
    have ha := hd_all (fun x hx h => by
      have hs : x = s3 := List.mem_singleton.mp h; subst hs; exact hsn3.2.2 (hm3 _ hx))
      hnd3 (List.nodup_singleton s3)
    have hb := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with h3 | h3s
      · exact hsn3.2.1 (hm3 _ h3)
      · exact hs23 (List.mem_singleton.mp h3s)) (List.nodup_singleton s2) ha
    have hc := hd_all (fun x hx h => by
      have hx2 := hm2 x hx
      rcases List.mem_append.mp h with h2s | h
      · exact hsn2.2.1 (List.mem_singleton.mp h2s ▸ hx2)
      · rcases List.mem_append.mp h with h3 | h3s
        · exact Finset.disjoint_left.mp hd23 hx2 (hm3 x h3)
        · exact hsn2.2.2 (List.mem_singleton.mp h3s ▸ hx2)) hnd2 hb
    have hd := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with h2 | h
      · exact hsn2.1 (hm2 _ h2)
      · rcases List.mem_append.mp h with h2s | h
        · exact hs12 (List.mem_singleton.mp h2s)
        · rcases List.mem_append.mp h with h3 | h3s
          · exact hsn3.1 (hm3 _ h3)
          · exact hs13 (List.mem_singleton.mp h3s)) (List.nodup_singleton s1) hc
    have he := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with h1s | h
      · exact hsn1.1 (List.mem_singleton.mp h1s ▸ hx1)
      · rcases List.mem_append.mp h with h2 | h
        · exact Finset.disjoint_left.mp hd12 hx1 (hm2 x h2)
        · rcases List.mem_append.mp h with h2s | h
          · exact hsn1.2.1 (List.mem_singleton.mp h2s ▸ hx1)
          · rcases List.mem_append.mp h with h3 | h3s
            · exact Finset.disjoint_left.mp hd13 hx1 (hm3 x h3)
            · exact hsn1.2.2 (List.mem_singleton.mp h3s ▸ hx1)) hnd1 hd
    simpa only [List.append_assoc] using he
  refine ⟨a1, s3, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_singleton]
    rcases hcover x with rfl | rfl | rfl | h1 | h2 | h3 <;> simp [*, hc1, hc2, hc3]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Explicit Hamiltonian path `p1 — s1 — p2 — s2 — s3 — p3` (Module #291).** -/
theorem hamPath_of_three_cut_three_comps_adj_s2s3 {G : SimpleGraph V}
    {s1 s2 s3 : V} (hs12 : s1 ≠ s2) (hs13 : s1 ≠ s3) (hs23 : s2 ≠ s3)
    (hs2s3 : G.Adj s2 s3)
    {C1 C2 C3 : Finset V}
    (hd12 : Disjoint C1 C2) (hd13 : Disjoint C1 C3) (hd23 : Disjoint C2 C3)
    (hsn1 : s1 ∉ C1 ∧ s2 ∉ C1 ∧ s3 ∉ C1)
    (hsn2 : s1 ∉ C2 ∧ s2 ∉ C2 ∧ s3 ∉ C2)
    (hsn3 : s1 ∉ C3 ∧ s2 ∉ C3 ∧ s3 ∉ C3)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = s3 ∨ x ∈ C1 ∨ x ∈ C2 ∨ x ∈ C3)
    {a1 a2 b1 b2 c1 c2 : V}
    (p1 : G.Walk a1 a2) (p2 : G.Walk b1 b2) (p3 : G.Walk c1 c2)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup) (hnd3 : p3.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1)
    (hm2 : ∀ x ∈ p2.support, x ∈ C2)
    (hm3 : ∀ x ∈ p3.support, x ∈ C3)
    (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hc2 : ∀ x ∈ C2, x ∈ p2.support)
    (hc3 : ∀ x ∈ C3, x ∈ p3.support)
    (he1 : G.Adj a2 s1) (he2 : G.Adj s1 b1)
    (he3 : G.Adj b2 s2) (he4 : G.Adj s3 c1) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let p : G.Walk a1 c2 :=
    p1.append (Walk.cons he1 (Walk.cons he2
      (p2.append (Walk.cons he3 (Walk.cons hs2s3 (Walk.cons he4 p3))))))
  have hsup : p.support = p1.support ++ [s1] ++ p2.support ++ [s2, s3] ++ p3.support := by
    simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_all : (p1.support ++ [s1] ++ p2.support ++ [s2, s3] ++ p3.support).Nodup := by
    have ha := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hsn3.2.1 (hm3 _ h)
      · exact hsn3.2.2 (hm3 _ h))
      (List.nodup_cons.mpr ⟨by simp [hs23], List.nodup_singleton s3⟩) hnd3
    have hb := hd_all (fun x hx h => by
      have hx2 := hm2 x hx
      rcases List.mem_append.mp h with h23s | h3
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h23s
        rcases h23s with rfl | rfl
        · exact hsn2.2.1 hx2
        · exact hsn2.2.2 hx2
      · exact Finset.disjoint_left.mp hd23 hx2 (hm3 x h3)) hnd2 ha
    have hc := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with h2 | h
      · exact hsn2.1 (hm2 _ h2)
      · rcases List.mem_append.mp h with h23s | h3
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h23s
          rcases h23s with rfl | rfl <;> [exact hs12 rfl; exact hs13 rfl]
        · exact hsn3.1 (hm3 _ h3)) (List.nodup_singleton s1) hb
    have hd := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with h1s | h
      · exact hsn1.1 (List.mem_singleton.mp h1s ▸ hx1)
      · rcases List.mem_append.mp h with h2 | h
        · exact Finset.disjoint_left.mp hd12 hx1 (hm2 x h2)
        · rcases List.mem_append.mp h with h23s | h3
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h23s
            rcases h23s with rfl | rfl
            · exact hsn1.2.1 hx1
            · exact hsn1.2.2 hx1
          · exact Finset.disjoint_left.mp hd13 hx1 (hm3 x h3)) hnd1 hc
    simpa only [List.append_assoc] using hd
  refine ⟨a1, c2, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton]
    rcases hcover x with rfl | rfl | rfl | h1 | h2 | h3 <;> simp [*, hc1, hc2, hc3]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa3Tree5ThreeComp
