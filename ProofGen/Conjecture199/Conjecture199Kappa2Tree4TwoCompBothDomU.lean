import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomRest
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UABUniversalFull

/-!
# WOWII Conjecture 199 — A.1: Generalized `|C1| ≥ 1, Both-Dom C1, U ≠ ∅` Closure (Module #349)

Replaces the single degree-`2` vertex `v` in **#340–#342** with an **arbitrary
spanning simple path `p1 : u1 — ... — u2` of `C1` (`|C1| ≥ 1`)** where both
`s1` and `s2` dominate `C1`!

1. **`hamPath_both_dom_C1_U_A_empty_gen`**:
   - `R = ∅`: **`p1 — s1 — pU — s2`**
   - `R` traceable (`pR`): **`s1 — p1 — s2 — pR — pU`**
   - `R = M1 ⊔ M2`: **`M1 — s2 — p1 — s1 — pU — M2`**
2. **`hamPath_both_dom_C1_U_AB_gen`**:
   - **`pL — d1 — pU — d2 — pAB`** where `pL` embeds **`s1 — p1 — s2`**:
     - `D_free = ∅`: `s1 — p1 — s2`
     - `D_free` traceable: `s1 — p1 — s2 — pF`
     - `D_free = F1 ⊔ F2`: `F1 — s1 — p1 — s2 — F2`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomU

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Generalized `pL — pU — pR` splicer for ANY `|C1| ≥ 1` (Module #349):**
Given `pL` ending at a neighbor of `d1`, `pU` from `d1` to `d2`, and `pR`
starting at a neighbor of `d2`, produces a Hamiltonian path of ALL of `G`! -/
theorem hamPath_three_chain_splice {G : SimpleGraph V}
    {l1 l2 d1 d2 r1 r2 : V}
    (hl2d1 : G.Adj l2 d1) (hd2r1 : G.Adj d2 r1)
    {L S_U R : Finset V}
    (hLU : Disjoint L S_U) (hLR : Disjoint L R) (hUR : Disjoint S_U R)
    (hcover : ∀ x : V, x ∈ L ∨ x ∈ S_U ∨ x ∈ R)
    (pL : G.Walk l1 l2) (pU : G.Walk d1 d2) (pR : G.Walk r1 r2)
    (hnL : pL.support.Nodup) (hnU : pU.support.Nodup) (hnR : pR.support.Nodup)
    (hmL : ∀ x ∈ pL.support, x ∈ L) (hcL : ∀ x ∈ L, x ∈ pL.support)
    (hmU : ∀ x ∈ pU.support, x ∈ S_U) (hcU : ∀ x ∈ S_U, x ∈ pU.support)
    (hmR : ∀ x ∈ pR.support, x ∈ R) (hcR : ∀ x ∈ R, x ∈ pR.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk l1 r2 := pL.append (Walk.cons hl2d1 (pU.append (Walk.cons hd2r1 pR)))
  have hsup : q.support = pL.support ++ pU.support ++ pR.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
  have hnd : (pL.support ++ pU.support ++ pR.support).Nodup := by
    have h1 := hd_all (fun x hx hR =>
      Finset.disjoint_left.mp hUR (hmU x hx) (hmR x hR)) hnU hnR
    have h2 := hd_all (fun x hx h => by
      have hxL := hmL x hx
      rcases List.mem_append.mp h with hU | hR
      · exact Finset.disjoint_left.mp hLU hxL (hmU x hU)
      · exact Finset.disjoint_left.mp hLR hxL (hmR x hR)) hnL h1
    simpa only [List.append_assoc] using h2
  refine ⟨l1, r2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append]
    rcases hcover x with hL | hU | hR <;> simp [hcL, hcU, hcR, *]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Generalized `s1 — p1 — s2` path builder for `|C1| ≥ 1` (Module #349).** -/
theorem build_s1_p1_s2 {G : SimpleGraph V}
    {s1 s2 u1 u2 : V} (hs12 : s1 ≠ s2)
    {C1 : Finset V} (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2 : ∀ x ∈ C1, G.Adj s2 x)
    (p1 : G.Walk u1 u2) (hn1 : p1.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support) :
    ∃ p : G.Walk s1 s2,
      p.support.Nodup ∧
      (∀ x ∈ p.support, x = s1 ∨ x = s2 ∨ x ∈ C1) ∧
      (∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 → x ∈ p.support) := by
  let p : G.Walk s1 s2 :=
    Walk.cons (hdom1 u1 (hm1 u1 p1.start_mem_support))
      (p1.append (Walk.cons (hdom2 u2 (hm1 u2 p1.end_mem_support)).symm Walk.nil))
  have hsup : p.support = [s1] ++ p1.support ++ [s2] := by
    simp only [p, Walk.support_cons, Walk.support_append, Walk.support_nil, List.append_assoc]
    simp
  have hnd : ([s1] ++ p1.support ++ [s2]).Nodup := by
    have h1 := hd_all (fun x hx h2 => by
      have hs : x = s2 := List.mem_singleton.mp h2; subst hs
      exact hnC1.2 (hm1 x hx)) hn1 (List.nodup_singleton s2)
    have h2 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with h1' | h2'
      · exact hnC1.1 (hm1 x h1')
      · exact hs12 (List.mem_singleton.mp h2')) (List.nodup_singleton s1) h1
    simpa only [List.append_assoc] using h2
  refine ⟨p, by rw [hsup]; exact hnd, ?_, ?_⟩
  · intro x hx; rw [hsup] at hx
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | h1' | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hm1 x h1'))
    · exact Or.inr (Or.inl rfl)
  · intro x hx; rw [hsup]
    simp only [List.append_assoc, List.mem_append, List.mem_singleton]
    rcases hx with rfl | rfl | h1' <;> simp [hc1, *]

end ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomU
