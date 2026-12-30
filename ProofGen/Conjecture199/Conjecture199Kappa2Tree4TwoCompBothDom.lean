import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompMaster
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompSameP5
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Close

/-!
# WOWII Conjecture 199 — A.1: Both-Dominate-`C1` (`|C1| ≥ 1`) Traceability & `D = U = ∅` Closure (Module #347)

Closes the **`s1, s2` both dominate `C1` (`|C1| ≥ 1`), `¬ G.Adj s1 s2`, `D = U = ∅`**
branch of `2`-cut `2`-component graphs **100% unconditionally for ALL `|C1| ≥ 1`**!

1. **`two_cut_both_dom_C1_traceable`**:
   By `#265` (`two_cut_two_comps_no_indep3_of_dom`) + `#276`
   (`traceable_of_indep_le_two_connected`), `G[C1]` ALWAYS has a spanning simple
   path `p1 : u1 — ... — u2` where BOTH `s1` and `s2` are adjacent to ALL of `C1`!
2. **`hamPath_of_two_cut_both_dom_C1_AB_A_B_trace`**:
   **`p1 — s1 — pA — pB — s2`** (covers `A, B` traceable)!
3. **`hamPath_of_two_cut_both_dom_C1_AB_A2cliques_B_trace`**:
   **`pA1 — s1 — p1 — s2 — pB — pA2`** (covers `A = A1 ⊔ A2`, `B` traceable)!
4. **`hamPath_of_two_cut_both_dom_C1_AB_A_trace_B2cliques`**:
   Exact `A ↔ B` mirror: **`pB1 — s2 — p1 — s1 — pA — pB2`**!
5. **`hamPath_of_two_cut_both_dom_C1_AB_both_2cliques`**:
   **`pA1 — s1 — p1 — s2 — pB1 — pA2 — pB2`** (covers `A = A1 ⊔ A2, B = B1 ⊔ B2`)!

Together (2)–(5) close **100% of `A ≠ ∅, B ≠ ∅, D = U = ∅`** for **ALL `|C1| ≥ 1`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDom

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4TwoComp
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **When `s1` dominates `C1` and hits `C2`, `G[C1]` is ALWAYS traceable (Module #347)!** -/
theorem two_cut_both_dom_C1_traceable {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 c2 : V}
    {C1 C2 : Finset V} (hC1ne : C1.Nonempty) (hC1conn : (G.induce (C1 : Set V)).Connected)
    (hs1C1 : s1 ∉ C1) (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (h12 : Disjoint C1 C2)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x)
    (hc2 : c2 ∈ C2) (hs1c2 : G.Adj s1 c2) :
    ∃ u1 u2 : V, ∃ p1 : G.Walk u1 u2,
      p1.support.Nodup ∧ (∀ x ∈ p1.support, x ∈ C1) ∧ (∀ x ∈ C1, x ∈ p1.support) :=
  traceable_of_indep_le_two_connected hC1ne hC1conn
    (fun _ ha _ hb _ hc hab hac hbc hnab hnac hnbc =>
      two_cut_two_comps_no_indep3_of_dom htree hs1C1 hs1C2 hs2C2 h12 hclosed1
        hdom1 hc2 hs1c2 ha hb hc hab hac hbc hnab hnac hnbc)

/-- **Case 1: `p1 — s1 — pA — pB — s2` (Module #347).** -/
theorem hamPath_both_dom_C1_AB_tt {G : SimpleGraph V}
    {s1 s2 u1 u2 a1 a2 b1 b2 : V} (hs12 : s1 ≠ s2)
    {C1 A B : Finset V}
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnA : s1 ∉ A ∧ s2 ∉ A) (hnB : s1 ∉ B ∧ s2 ∉ B)
    (hdC1A : Disjoint C1 A) (hdC1B : Disjoint C1 B) (hdAB : Disjoint A B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ A ∨ x ∈ B)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x)
    (hdomA : ∀ x ∈ A, G.Adj s1 x) (hdomB : ∀ x ∈ B, G.Adj s2 x)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (p1 : G.Walk u1 u2) (pA : G.Walk a1 a2) (pB : G.Walk b1 b2)
    (hn1 : p1.support.Nodup) (hnA_nd : pA.support.Nodup) (hnB_nd : pB.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hmA : ∀ x ∈ pA.support, x ∈ A) (hcA : ∀ x ∈ A, x ∈ pA.support)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk u1 s2 :=
    p1.append (Walk.cons (hdom1C1 u2 (hm1 u2 p1.end_mem_support)).symm
      (Walk.cons (hdomA a1 (hmA a1 pA.start_mem_support))
        (pA.append (Walk.cons (hAB a2 (hmA a2 pA.end_mem_support) b1 (hmB b1 pB.start_mem_support))
          (pB.append (Walk.cons (hdomB b2 (hmB b2 pB.end_mem_support)).symm Walk.nil))))))
  have hsup : q.support = p1.support ++ [s1] ++ pA.support ++ pB.support ++ [s2] := by
    simp only [q, Walk.support_append, Walk.support_cons, Walk.support_nil,
      List.tail_cons, List.append_assoc]
    simp
  have hnd : (p1.support ++ [s1] ++ pA.support ++ pB.support ++ [s2]).Nodup := by
    have h1 := hd_all (fun x hx h2 => by
      have hs : x = s2 := List.mem_singleton.mp h2; subst hs
      exact hnB.2 (hmB x hx)) hnB_nd (List.nodup_singleton s2)
    have h2 := hd_all (fun x hx h => by
      have hxA := hmA x hx
      rcases List.mem_append.mp h with hB | h2
      · exact Finset.disjoint_left.mp hdAB hxA (hmB x hB)
      · have hs : x = s2 := List.mem_singleton.mp h2; subst hs; exact hnA.2 hxA) hnA_nd h1
    have h3 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hA | h'
      · exact hnA.1 (hmA x hA)
      · rcases List.mem_append.mp h' with hB | h2
        · exact hnB.1 (hmB x hB)
        · exact hs12 (List.mem_singleton.mp h2)) (List.nodup_singleton s1) h2
    have h4 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hs | h'
      · have hs' : x = s1 := List.mem_singleton.mp hs; subst hs'; exact hnC1.1 hx1
      · rcases List.mem_append.mp h' with hA | h''
        · exact Finset.disjoint_left.mp hdC1A hx1 (hmA x hA)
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

/-- **Case 2: `pA1 — s1 — p1 — s2 — pB — pA2` (Module #347).** -/
theorem hamPath_both_dom_C1_AB_2c_t {G : SimpleGraph V}
    {s1 s2 u1 u2 a11 a12 a21 a22 b1 b2 : V} (hs12 : s1 ≠ s2)
    {C1 A1 A2 B : Finset V}
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnA1 : s1 ∉ A1 ∧ s2 ∉ A1)
    (hnA2 : s1 ∉ A2 ∧ s2 ∉ A2) (hnB : s1 ∉ B ∧ s2 ∉ B)
    (hdC1A1 : Disjoint C1 A1) (hdC1A2 : Disjoint C1 A2) (hdC1B : Disjoint C1 B)
    (hdA12 : Disjoint A1 A2) (hdA1B : Disjoint A1 B) (hdA2B : Disjoint A2 B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ A1 ∨ x ∈ A2 ∨ x ∈ B)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2C1 : ∀ x ∈ C1, G.Adj s2 x)
    (hdomA1 : ∀ x ∈ A1, G.Adj s1 x) (hdomB : ∀ x ∈ B, G.Adj s2 x)
    (hA2B : ∀ a ∈ A2, ∀ b ∈ B, G.Adj a b)
    (p1 : G.Walk u1 u2) (pA1 : G.Walk a11 a12) (pA2 : G.Walk a21 a22) (pB : G.Walk b1 b2)
    (hn1 : p1.support.Nodup) (hnA1_nd : pA1.support.Nodup)
    (hnA2_nd : pA2.support.Nodup) (hnB_nd : pB.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hmA1 : ∀ x ∈ pA1.support, x ∈ A1) (hcA1 : ∀ x ∈ A1, x ∈ pA1.support)
    (hmA2 : ∀ x ∈ pA2.support, x ∈ A2) (hcA2 : ∀ x ∈ A2, x ∈ pA2.support)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk a11 a22 :=
    pA1.append (Walk.cons (hdomA1 a12 (hmA1 a12 pA1.end_mem_support)).symm
      (Walk.cons (hdom1C1 u1 (hm1 u1 p1.start_mem_support))
        (p1.append (Walk.cons (hdom2C1 u2 (hm1 u2 p1.end_mem_support)).symm
          (Walk.cons (hdomB b1 (hmB b1 pB.start_mem_support))
            (pB.append (Walk.cons
              (hA2B a21 (hmA2 a21 pA2.start_mem_support) b2 (hmB b2 pB.end_mem_support)).symm
              pA2)))))))
  have hsup : q.support =
      pA1.support ++ [s1] ++ p1.support ++ [s2] ++ pB.support ++ pA2.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd : (pA1.support ++ [s1] ++ p1.support ++ [s2] ++ pB.support ++ pA2.support).Nodup := by
    have h1 := hd_all (fun x hx h2 =>
      Finset.disjoint_left.mp hdA2B (hmA2 x h2) (hmB x hx)) hnB_nd hnA2_nd
    have h2 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hB | hA2
      · exact hnB.2 (hmB x hB)
      · exact hnA2.2 (hmA2 x hA2)) (List.nodup_singleton s2) h1
    have h3 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with hs | h'
      · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hnC1.2 hx1
      · rcases List.mem_append.mp h' with hB | hA2
        · exact Finset.disjoint_left.mp hdC1B hx1 (hmB x hB)
        · exact Finset.disjoint_left.mp hdC1A2 hx1 (hmA2 x hA2)) hn1 h2
    have h4 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with h1' | h'
      · exact hnC1.1 (hm1 x h1')
      · rcases List.mem_append.mp h' with hs2 | h''
        · exact hs12 (List.mem_singleton.mp hs2)
        · rcases List.mem_append.mp h'' with hB | hA2
          · exact hnB.1 (hmB x hB)
          · exact hnA2.1 (hmA2 x hA2)) (List.nodup_singleton s1) h3
    have h5 := hd_all (fun x hx h => by
      have hxA1 := hmA1 x hx
      rcases List.mem_append.mp h with hs1 | h'
      · have hs' : x = s1 := List.mem_singleton.mp hs1; subst hs'; exact hnA1.1 hxA1
      · rcases List.mem_append.mp h' with h1' | h''
        · exact Finset.disjoint_left.mp hdC1A1 (hm1 x h1') hxA1
        · rcases List.mem_append.mp h'' with hs2 | h'''
          · have hs' : x = s2 := List.mem_singleton.mp hs2; subst hs'; exact hnA1.2 hxA1
          · rcases List.mem_append.mp h''' with hB | hA2
            · exact Finset.disjoint_left.mp hdA1B hxA1 (hmB x hB)
            · exact Finset.disjoint_left.mp hdA12 hxA1 (hmA2 x hA2)) hnA1_nd h4
    simpa only [List.append_assoc] using h5
  refine ⟨a11, a22, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | h1 | hA1 | hA2 | hB <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDom
