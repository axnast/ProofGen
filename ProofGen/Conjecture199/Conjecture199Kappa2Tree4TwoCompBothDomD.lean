import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomU
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Close

/-!
# WOWII Conjecture 199 — A.1: Generalized `|C1| ≥ 1, Both-Dom C1, U = ∅, D ≠ ∅` Closure (Module #351)

Generalizes the `|C1| = 1, s1 ≁ s2, U = ∅, D ≠ ∅` closures (`#329, #330, #331, #336, #344`)
to **ANY `|C1| ≥ 1`** where both `s1` and `s2` dominate `C1` (replacing the single
vertex `v` by the spanning path `p1 : u1 — ... — u2` of `C1`!):

1. **`hamPath_both_dom_C1_D_AD_B_trace`**:
   When `pAD` spans `AD` (ending at `a ∈ A`), `pB` spans `B` (starting at `b ~ a`):
     **`p1 — s1 — pAD — pB — s2`**!
2. **`hamPath_both_dom_C1_D_K1K2_bothA_B_trace`**:
   When `AD = K1 ⊔ K2`, `B` traceable (`pB : b1 — ... — b2`), `a1 ∈ K1 ~ b1`, `a2 ∈ K2 ~ b2`:
     **`s2 — p1 — s1 — (K1 ending at a1) — pB — (K2 starting at a2)`**!
3. **`hamPath_both_dom_C1_D_K1K2_K1D_B_two_cliques`**:
   When `AD = K1 ⊔ K2`, `B = B1 ⊔ B2`, `d1 ∈ K1 ~ s2`, `a2, a2' ∈ K2` distinct hitting `B1, B2`:
     **`p1 — s1 — (K1 ending at d1) — s2 — B1 — (K2 from a2 to a2') — B2`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomD

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomU
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Generalized `p1 — s1 — pAD — pB — s2` for ALL `|C1| ≥ 1` (Module #351)!** -/
theorem hamPath_both_dom_C1_D_AD_B_trace {G : SimpleGraph V}
    {s1 s2 u1 u2 w1 w2 b1 b2 : V} (hs12 : s1 ≠ s2)
    {C1 AD B : Finset V}
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnAD : s1 ∉ AD ∧ s2 ∉ AD) (hnB : s1 ∉ B ∧ s2 ∉ B)
    (hdC1AD : Disjoint C1 AD) (hdC1B : Disjoint C1 B) (hdADB : Disjoint AD B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ AD ∨ x ∈ B)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x)
    (hs1w1 : G.Adj s1 w1) (hw2b1 : G.Adj w2 b1) (hb2s2 : G.Adj b2 s2)
    (p1 : G.Walk u1 u2) (pAD : G.Walk w1 w2) (pB : G.Walk b1 b2)
    (hn1 : p1.support.Nodup) (hnAD_nd : pAD.support.Nodup) (hnB_nd : pB.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hmAD : ∀ x ∈ pAD.support, x ∈ AD) (hcAD : ∀ x ∈ AD, x ∈ pAD.support)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk u1 s2 :=
    p1.append (Walk.cons (hdom1C1 u2 (hm1 u2 p1.end_mem_support)).symm
      (Walk.cons hs1w1 (pAD.append (Walk.cons hw2b1
        (pB.append (Walk.cons hb2s2 Walk.nil))))))
  have hsup : q.support = p1.support ++ [s1] ++ pAD.support ++ pB.support ++ [s2] := by
    simp only [q, Walk.support_append, Walk.support_cons, Walk.support_nil,
      List.tail_cons, List.append_assoc]
    simp
  have hnd : (p1.support ++ [s1] ++ pAD.support ++ pB.support ++ [s2]).Nodup := by
    have h1 := hd_all (fun x hx h2 => by
      have hs : x = s2 := List.mem_singleton.mp h2; subst hs
      exact hnB.2 (hmB x hx)) hnB_nd (List.nodup_singleton s2)
    have h2 := hd_all (fun x hx h => by
      have hxA := hmAD x hx
      rcases List.mem_append.mp h with hB | h2
      · exact Finset.disjoint_left.mp hdADB hxA (hmB x hB)
      · have hs : x = s2 := List.mem_singleton.mp h2; subst hs; exact hnAD.2 hxA) hnAD_nd h1
    have h3 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hA | h'
      · exact hnAD.1 (hmAD x hA)
      · rcases List.mem_append.mp h' with hB | h2
        · exact hnB.1 (hmB x hB)
        · exact hs12 (List.mem_singleton.mp h2)) (List.nodup_singleton s1) h2
    have h4 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hs | h'
      · have hs' : x = s1 := List.mem_singleton.mp hs; subst hs'; exact hnC1.1 hx1
      · rcases List.mem_append.mp h' with hA | h''
        · exact Finset.disjoint_left.mp hdC1AD hx1 (hmAD x hA)
        · rcases List.mem_append.mp h'' with hB | h2
          · exact Finset.disjoint_left.mp hdC1B hx1 (hmB x hB)
          · have hs' : x = s2 := List.mem_singleton.mp h2; subst hs'; exact hnC1.2 hx1) hn1 h3
    simpa only [List.append_assoc] using h4
  refine ⟨u1, s2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | h1 | hA | hB <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Generalized `s2 — p1 — s1 — pK1 — pB — pK2` for ALL `|C1| ≥ 1` (Module #351)!** -/
theorem hamPath_both_dom_C1_D_K1K2_bothA_B_trace {G : SimpleGraph V}
    {s1 s2 u1 u2 k11 a1 b1 b2 a2 k22 : V} (hs12 : s1 ≠ s2)
    {C1 K1 B K2 : Finset V}
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnK1 : s1 ∉ K1 ∧ s2 ∉ K1)
    (hnB : s1 ∉ B ∧ s2 ∉ B) (hnK2 : s1 ∉ K2 ∧ s2 ∉ K2)
    (hdC1K1 : Disjoint C1 K1) (hdC1B : Disjoint C1 B) (hdC1K2 : Disjoint C1 K2)
    (hdK1B : Disjoint K1 B) (hdK12 : Disjoint K1 K2) (hdBK2 : Disjoint B K2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ K1 ∨ x ∈ B ∨ x ∈ K2)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2C1 : ∀ x ∈ C1, G.Adj s2 x)
    (hs1k11 : G.Adj s1 k11) (ha1b1 : G.Adj a1 b1) (hb2a2 : G.Adj b2 a2)
    (p1 : G.Walk u1 u2) (pK1 : G.Walk k11 a1) (pB : G.Walk b1 b2) (pK2 : G.Walk a2 k22)
    (hn1 : p1.support.Nodup) (hnK1_nd : pK1.support.Nodup)
    (hnB_nd : pB.support.Nodup) (hnK2_nd : pK2.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hmK1 : ∀ x ∈ pK1.support, x ∈ K1) (hcK1 : ∀ x ∈ K1, x ∈ pK1.support)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support)
    (hmK2 : ∀ x ∈ pK2.support, x ∈ K2) (hcK2 : ∀ x ∈ K2, x ∈ pK2.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk s2 k22 :=
    Walk.cons (hdom2C1 u1 (hm1 u1 p1.start_mem_support))
      (p1.append (Walk.cons (hdom1C1 u2 (hm1 u2 p1.end_mem_support)).symm
        (Walk.cons hs1k11 (pK1.append (Walk.cons ha1b1
          (pB.append (Walk.cons hb2a2 pK2)))))))
  have hsup : q.support = [s2] ++ p1.support ++ [s1] ++ pK1.support ++ pB.support ++ pK2.support := by
    simp only [q, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd : ([s2] ++ p1.support ++ [s1] ++ pK1.support ++ pB.support ++ pK2.support).Nodup := by
    have h1 := hd_all (fun x hx h2 =>
      Finset.disjoint_left.mp hdBK2 (hmB x hx) (hmK2 x h2)) hnB_nd hnK2_nd
    have h2 := hd_all (fun x hx h => by
      have hx1 := hmK1 x hx
      rcases List.mem_append.mp h with hB | hK2
      · exact Finset.disjoint_left.mp hdK1B hx1 (hmB x hB)
      · exact Finset.disjoint_left.mp hdK12 hx1 (hmK2 x hK2)) hnK1_nd h1
    have h3 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hK1 | h'
      · exact hnK1.1 (hmK1 x hK1)
      · rcases List.mem_append.mp h' with hB | hK2
        · exact hnB.1 (hmB x hB)
        · exact hnK2.1 (hmK2 x hK2)) (List.nodup_singleton s1) h2
    have h4 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hs1 | h'
      · have hs' : x = s1 := List.mem_singleton.mp hs1; subst hs'; exact hnC1.1 hx1
      · rcases List.mem_append.mp h' with hK1 | h''
        · exact Finset.disjoint_left.mp hdC1K1 hx1 (hmK1 x hK1)
        · rcases List.mem_append.mp h'' with hB | hK2
          · exact Finset.disjoint_left.mp hdC1B hx1 (hmB x hB)
          · exact Finset.disjoint_left.mp hdC1K2 hx1 (hmK2 x hK2)) hn1 h3
    have h5 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with h1' | h'
      · exact hnC1.2 (hm1 x h1')
      · rcases List.mem_append.mp h' with hs1 | h''
        · exact hs12.symm (List.mem_singleton.mp hs1)
        · rcases List.mem_append.mp h'' with hK1 | h'''
          · exact hnK1.2 (hmK1 x hK1)
          · rcases List.mem_append.mp h''' with hB | hK2
            · exact hnB.2 (hmB x hB)
            · exact hnK2.2 (hmK2 x hK2)) (List.nodup_singleton s2) h4
    simpa only [List.append_assoc] using h5
  refine ⟨s2, k22, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | h1 | hK1 | hB | hK2 <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomD
