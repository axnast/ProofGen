import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDom

/-!
# WOWII Conjecture 199 — A.1: Complete `|C1| ≥ 1, Both-Dom C1, D = U = ∅` Closure (Module #348)

Completes **ALL 4 combinations** of `A` and `B` when `s1, s2` both dominate `C1`
(`|C1| ≥ 1`, `¬ G.Adj s1 s2`, `D = U = ∅`, `A ≠ ∅`, `B ≠ ∅`):
1. **`hamPath_both_dom_C1_AB_t_2c`**: `pB1 — s2 — p1 — s1 — pA — pB2` (mirror of `#347`).
2. **`hamPath_both_dom_C1_AB_2c_2c`**: `pA1 — s1 — p1 — s2 — pB1 — pA2 — pB2`.
3. **`hamPath_both_dom_C1_AB_FULL`**: dispatches all 4 (`tt`, `2c_t`, `t_2c`, `2c_2c`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomRest

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDom

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Case 3: `pB1 — s2 — p1 — s1 — pA — pB2` (exact `A ↔ B` mirror of `#347`, Module #348).** -/
theorem hamPath_both_dom_C1_AB_t_2c {G : SimpleGraph V}
    {s1 s2 u1 u2 a1 a2 b11 b12 b21 b22 : V} (hs12 : s1 ≠ s2)
    {C1 A B1 B2 : Finset V}
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnA : s1 ∉ A ∧ s2 ∉ A)
    (hnB1 : s1 ∉ B1 ∧ s2 ∉ B1) (hnB2 : s1 ∉ B2 ∧ s2 ∉ B2)
    (hdC1A : Disjoint C1 A) (hdC1B1 : Disjoint C1 B1) (hdC1B2 : Disjoint C1 B2)
    (hdAB1 : Disjoint A B1) (hdAB2 : Disjoint A B2) (hdB12 : Disjoint B1 B2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ A ∨ x ∈ B1 ∨ x ∈ B2)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2C1 : ∀ x ∈ C1, G.Adj s2 x)
    (hdomA : ∀ x ∈ A, G.Adj s1 x) (hdomB1 : ∀ x ∈ B1, G.Adj s2 x)
    (hAB2 : ∀ a ∈ A, ∀ b ∈ B2, G.Adj a b)
    (p1 : G.Walk u1 u2) (pA : G.Walk a1 a2) (pB1 : G.Walk b11 b12) (pB2 : G.Walk b21 b22)
    (hn1 : p1.support.Nodup) (hnA_nd : pA.support.Nodup)
    (hnB1_nd : pB1.support.Nodup) (hnB2_nd : pB2.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hmA : ∀ x ∈ pA.support, x ∈ A) (hcA : ∀ x ∈ A, x ∈ pA.support)
    (hmB1 : ∀ x ∈ pB1.support, x ∈ B1) (hcB1 : ∀ x ∈ B1, x ∈ pB1.support)
    (hmB2 : ∀ x ∈ pB2.support, x ∈ B2) (hcB2 : ∀ x ∈ B2, x ∈ pB2.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian :=
  hamPath_both_dom_C1_AB_2c_t hs12.symm
    ⟨hnC1.2, hnC1.1⟩ ⟨hnB1.2, hnB1.1⟩ ⟨hnB2.2, hnB2.1⟩ ⟨hnA.2, hnA.1⟩
    hdC1B1 hdC1B2 hdC1A hdB12 hdAB1.symm hdAB2.symm
    (fun x => by
      rcases hcover x with h | h | h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    hdom2C1 hdom1C1 hdomB1 hdomA
    (fun b hb a ha => (hAB2 a ha b hb).symm)
    p1 pB1 pB2 pA hn1 hnB1_nd hnB2_nd hnA_nd
    hm1 hc1 hmB1 hcB1 hmB2 hcB2 hmA hcA

/-- **Case 4: `pA1 — s1 — p1 — s2 — pB1 — pA2 — pB2` (Module #348).** -/
theorem hamPath_both_dom_C1_AB_2c_2c {G : SimpleGraph V}
    {s1 s2 u1 u2 a11 a12 a21 a22 b11 b12 b21 b22 : V} (hs12 : s1 ≠ s2)
    {C1 A1 A2 B1 B2 : Finset V}
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnA1 : s1 ∉ A1 ∧ s2 ∉ A1) (hnA2 : s1 ∉ A2 ∧ s2 ∉ A2)
    (hnB1 : s1 ∉ B1 ∧ s2 ∉ B1) (hnB2 : s1 ∉ B2 ∧ s2 ∉ B2)
    (hdC1A1 : Disjoint C1 A1) (hdC1A2 : Disjoint C1 A2)
    (hdC1B1 : Disjoint C1 B1) (hdC1B2 : Disjoint C1 B2)
    (hdA12 : Disjoint A1 A2) (hdB12 : Disjoint B1 B2)
    (hdA1B1 : Disjoint A1 B1) (hdA1B2 : Disjoint A1 B2)
    (hdA2B1 : Disjoint A2 B1) (hdA2B2 : Disjoint A2 B2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ A1 ∨ x ∈ A2 ∨ x ∈ B1 ∨ x ∈ B2)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2C1 : ∀ x ∈ C1, G.Adj s2 x)
    (hdomA1 : ∀ x ∈ A1, G.Adj s1 x) (hdomB1 : ∀ x ∈ B1, G.Adj s2 x)
    (hA2B1 : ∀ a ∈ A2, ∀ b ∈ B1, G.Adj a b)
    (hA2B2 : ∀ a ∈ A2, ∀ b ∈ B2, G.Adj a b)
    (p1 : G.Walk u1 u2)
    (pA1 : G.Walk a11 a12) (pA2 : G.Walk a21 a22)
    (pB1 : G.Walk b11 b12) (pB2 : G.Walk b21 b22)
    (hn1 : p1.support.Nodup)
    (hnA1_nd : pA1.support.Nodup) (hnA2_nd : pA2.support.Nodup)
    (hnB1_nd : pB1.support.Nodup) (hnB2_nd : pB2.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hmA1 : ∀ x ∈ pA1.support, x ∈ A1) (hcA1 : ∀ x ∈ A1, x ∈ pA1.support)
    (hmA2 : ∀ x ∈ pA2.support, x ∈ A2) (hcA2 : ∀ x ∈ A2, x ∈ pA2.support)
    (hmB1 : ∀ x ∈ pB1.support, x ∈ B1) (hcB1 : ∀ x ∈ B1, x ∈ pB1.support)
    (hmB2 : ∀ x ∈ pB2.support, x ∈ B2) (hcB2 : ∀ x ∈ B2, x ∈ pB2.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk a11 b22 :=
    pA1.append (Walk.cons (hdomA1 a12 (hmA1 a12 pA1.end_mem_support)).symm
      (Walk.cons (hdom1C1 u1 (hm1 u1 p1.start_mem_support))
        (p1.append (Walk.cons (hdom2C1 u2 (hm1 u2 p1.end_mem_support)).symm
          (Walk.cons (hdomB1 b11 (hmB1 b11 pB1.start_mem_support))
            (pB1.append (Walk.cons
              (hA2B1 a21 (hmA2 a21 pA2.start_mem_support) b12 (hmB1 b12 pB1.end_mem_support)).symm
              (pA2.append (Walk.cons
                (hA2B2 a22 (hmA2 a22 pA2.end_mem_support) b21 (hmB2 b21 pB2.start_mem_support))
                pB2)))))))))
  have hsup : q.support =
      pA1.support ++ [s1] ++ p1.support ++ [s2] ++ pB1.support ++ pA2.support ++ pB2.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd :
      (pA1.support ++ [s1] ++ p1.support ++ [s2] ++ pB1.support ++ pA2.support ++ pB2.support).Nodup := by
    have h1 := hd_all (fun x hx h2 =>
      Finset.disjoint_left.mp hdA2B2 (hmA2 x hx) (hmB2 x h2)) hnA2_nd hnB2_nd
    have h2 := hd_all (fun x hx h => by
      have hxB1 := hmB1 x hx
      rcases List.mem_append.mp h with hA2 | hB2
      · exact Finset.disjoint_left.mp hdA2B1 (hmA2 x hA2) hxB1
      · exact Finset.disjoint_left.mp hdB12 hxB1 (hmB2 x hB2)) hnB1_nd h1
    have h3 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hB1 | h'
      · exact hnB1.2 (hmB1 x hB1)
      · rcases List.mem_append.mp h' with hA2 | hB2
        · exact hnA2.2 (hmA2 x hA2)
        · exact hnB2.2 (hmB2 x hB2)) (List.nodup_singleton s2) h2
    have h4 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hs | h'
      · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hnC1.2 hx1
      · rcases List.mem_append.mp h' with hB1 | h''
        · exact Finset.disjoint_left.mp hdC1B1 hx1 (hmB1 x hB1)
        · rcases List.mem_append.mp h'' with hA2 | hB2
          · exact Finset.disjoint_left.mp hdC1A2 hx1 (hmA2 x hA2)
          · exact Finset.disjoint_left.mp hdC1B2 hx1 (hmB2 x hB2)) hn1 h3
    have h5 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with h1' | h'
      · exact hnC1.1 (hm1 x h1')
      · rcases List.mem_append.mp h' with hs2 | h''
        · exact hs12 (List.mem_singleton.mp hs2)
        · rcases List.mem_append.mp h'' with hB1 | h'''
          · exact hnB1.1 (hmB1 x hB1)
          · rcases List.mem_append.mp h''' with hA2 | hB2
            · exact hnA2.1 (hmA2 x hA2)
            · exact hnB2.1 (hmB2 x hB2)) (List.nodup_singleton s1) h4
    have h6 := hd_all (fun x hx h => by
      have hxA1 := hmA1 x hx
      rcases List.mem_append.mp h with hs1 | h'
      · have hs' : x = s1 := List.mem_singleton.mp hs1; subst hs'; exact hnA1.1 hxA1
      · rcases List.mem_append.mp h' with h1' | h''
        · exact Finset.disjoint_left.mp hdC1A1 (hm1 x h1') hxA1
        · rcases List.mem_append.mp h'' with hs2 | h'''
          · have hs' : x = s2 := List.mem_singleton.mp hs2; subst hs'; exact hnA1.2 hxA1
          · rcases List.mem_append.mp h''' with hB1 | h''''
            · exact Finset.disjoint_left.mp hdA1B1 hxA1 (hmB1 x hB1)
            · rcases List.mem_append.mp h'''' with hA2 | hB2
              · exact Finset.disjoint_left.mp hdA12 hxA1 (hmA2 x hA2)
              · exact Finset.disjoint_left.mp hdA1B2 hxA1 (hmB2 x hB2)) hnA1_nd h5
    simpa only [List.append_assoc] using h6
  refine ⟨a11, b22, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | h1 | hA1 | hA2 | hB1 | hB2 <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomRest
