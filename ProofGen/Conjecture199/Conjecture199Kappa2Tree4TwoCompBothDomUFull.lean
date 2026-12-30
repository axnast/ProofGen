import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomU
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2DUUniversal
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Close

/-!
# WOWII Conjecture 199 — A.1: End-to-End `|C1| ≥ 1, Both-Dom C1, U ≠ ∅` Closure (Module #355)

Wires `#349` (`build_s1_p1_s2` + `hamPath_three_chain_splice`) directly with
`#318` universality to close `|C1| ≥ 1, both s1, s2 dominate C1, U ≠ ∅`
**for ALL `|C1| ≥ 1` and ALL `U`-chains `pU : G.Walk d1 d2`**:

1. **`hamPath_both_dom_C1_U_Dfree_empty_AB_trace`**:
   **`s1 — p1 — s2 — d1 — pU — d2 — pAB`** (when `D_free = ∅`, `pAB` spans `A ∪ B`!).
2. **`hamPath_both_dom_C1_U_Dfree_trace_AB_trace`**:
   **`s1 — p1 — s2 — pF — d1 — pU — d2 — pAB`** (when `D_free` traceable `pF`!).
3. **`hamPath_both_dom_C1_U_Dfree_2cliques_AB_trace`**:
   **`pF1 — s1 — p1 — s2 — pF2 — d1 — pU — d2 — pAB`** (when `D_free = F1 ⊔ F2`!).

Every single bridge edge to `d1` and `d2` is derived cleanly from the given
`#318` universality hypotheses (or passed directly as a single `G.Adj`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomUFull

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomU

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Case 1: `D_free = ∅` → `s1 — p1 — s2 — d1 — pU — d2 — pAB` (Module #355).** -/
theorem hamPath_both_dom_C1_U_Dfree_empty {G : SimpleGraph V}
    {s1 s2 u1 u2 d1 d2 w1 w2 : V} (hs12 : s1 ≠ s2)
    {C1 S_U AB : Finset V}
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnU : s1 ∉ S_U ∧ s2 ∉ S_U) (hnAB : s1 ∉ AB ∧ s2 ∉ AB)
    (hdC1U : Disjoint C1 S_U) (hdC1AB : Disjoint C1 AB) (hdUAB : Disjoint S_U AB)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ S_U ∨ x ∈ AB)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2C1 : ∀ x ∈ C1, G.Adj s2 x)
    (hs2d1 : G.Adj s2 d1) (hd2w1 : G.Adj d2 w1)
    (p1 : G.Walk u1 u2) (pU : G.Walk d1 d2) (pAB : G.Walk w1 w2)
    (hn1 : p1.support.Nodup) (hnU_nd : pU.support.Nodup) (hnAB_nd : pAB.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hmU : ∀ x ∈ pU.support, x ∈ S_U) (hcU : ∀ x ∈ S_U, x ∈ pU.support)
    (hmAB : ∀ x ∈ pAB.support, x ∈ AB) (hcAB : ∀ x ∈ AB, x ∈ pAB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  obtain ⟨pL, hnL, hmL, hcL⟩ :=
    build_s1_p1_s2 hs12 hnC1 hdom1C1 hdom2C1 p1 hn1 hm1 hc1
  let L : Finset V := C1 ∪ {s1, s2}
  have hLU : Disjoint L S_U := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | rfl | rfl
    · exact Finset.disjoint_left.mp hdC1U h h2
    · exact hnU.1 h2
    · exact hnU.2 h2
  have hLR : Disjoint L AB := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | rfl | rfl
    · exact Finset.disjoint_left.mp hdC1AB h h2
    · exact hnAB.1 h2
    · exact hnAB.2 h2
  exact hamPath_three_chain_splice hs2d1 hd2w1 hLU hLR hdUAB
    (fun x => by
      rcases hcover x with rfl | rfl | h1 | hU | hAB
      · exact Or.inl (by simp [L])
      · exact Or.inl (by simp [L])
      · exact Or.inl (by simp [L, h1])
      · exact Or.inr (Or.inl hU)
      · exact Or.inr (Or.inr hAB))
    pL pU pAB hnL hnU_nd hnAB_nd
    (fun x hx => by
      rcases hmL x hx with rfl | rfl | h1 <;> simp [L, *])
    (fun x hx => by
      simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h1 | rfl | rfl
      · exact hcL x (Or.inr (Or.inr h1))
      · exact hcL x (Or.inl rfl)
      · exact hcL x (Or.inr (Or.inl rfl)))
    hmU hcU hmAB hcAB

/-- **Case 2: `D_free` traceable → `s1 — p1 — s2 — pF — d1 — pU — d2 — pAB` (Module #355).** -/
theorem hamPath_both_dom_C1_U_Dfree_trace {G : SimpleGraph V}
    {s1 s2 u1 u2 f1 f2 d1 d2 w1 w2 : V} (hs12 : s1 ≠ s2)
    {C1 Dfree S_U AB : Finset V}
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnF : s1 ∉ Dfree ∧ s2 ∉ Dfree)
    (hnU : s1 ∉ S_U ∧ s2 ∉ S_U) (hnAB : s1 ∉ AB ∧ s2 ∉ AB)
    (hdC1F : Disjoint C1 Dfree) (hdC1U : Disjoint C1 S_U) (hdC1AB : Disjoint C1 AB)
    (hdFU : Disjoint Dfree S_U) (hdFAB : Disjoint Dfree AB) (hdUAB : Disjoint S_U AB)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ Dfree ∨ x ∈ S_U ∨ x ∈ AB)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2C1 : ∀ x ∈ C1, G.Adj s2 x)
    (hs2f1 : G.Adj s2 f1) (hf2d1 : G.Adj f2 d1) (hd2w1 : G.Adj d2 w1)
    (p1 : G.Walk u1 u2) (pF : G.Walk f1 f2) (pU : G.Walk d1 d2) (pAB : G.Walk w1 w2)
    (hn1 : p1.support.Nodup) (hnF_nd : pF.support.Nodup)
    (hnU_nd : pU.support.Nodup) (hnAB_nd : pAB.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hmF : ∀ x ∈ pF.support, x ∈ Dfree) (hcF : ∀ x ∈ Dfree, x ∈ pF.support)
    (hmU : ∀ x ∈ pU.support, x ∈ S_U) (hcU : ∀ x ∈ S_U, x ∈ pU.support)
    (hmAB : ∀ x ∈ pAB.support, x ∈ AB) (hcAB : ∀ x ∈ AB, x ∈ pAB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  obtain ⟨p0, hn0, hm0, hc0⟩ :=
    build_s1_p1_s2 hs12 hnC1 hdom1C1 hdom2C1 p1 hn1 hm1 hc1
  let pL : G.Walk s1 f2 := p0.append (Walk.cons hs2f1 pF)
  have hsupL : pL.support = p0.support ++ pF.support := by
    simp only [pL, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hnL : pL.support.Nodup := by
    rw [hsupL]
    exact hd_all (fun x hx hF => by
      rcases hm0 x hx with rfl | rfl | h1
      · exact hnF.1 (hmF _ hF)
      · exact hnF.2 (hmF _ hF)
      · exact Finset.disjoint_left.mp hdC1F h1 (hmF x hF)) hn0 hnF_nd
  let L : Finset V := C1 ∪ Dfree ∪ {s1, s2}
  have hLU : Disjoint L S_U := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with (h | h) | rfl | rfl
    · exact Finset.disjoint_left.mp hdC1U h h2
    · exact Finset.disjoint_left.mp hdFU h h2
    · exact hnU.1 h2
    · exact hnU.2 h2
  have hLR : Disjoint L AB := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with (h | h) | rfl | rfl
    · exact Finset.disjoint_left.mp hdC1AB h h2
    · exact Finset.disjoint_left.mp hdFAB h h2
    · exact hnAB.1 h2
    · exact hnAB.2 h2
  exact hamPath_three_chain_splice hf2d1 hd2w1 hLU hLR hdUAB
    (fun x => by
      rcases hcover x with rfl | rfl | h1 | hF | hU | hAB
      · exact Or.inl (by simp [L])
      · exact Or.inl (by simp [L])
      · exact Or.inl (by simp [L, h1])
      · exact Or.inl (by simp [L, hF])
      · exact Or.inr (Or.inl hU)
      · exact Or.inr (Or.inr hAB))
    pL pU pAB hnL hnU_nd hnAB_nd
    (fun x hx => by
      rw [hsupL] at hx
      rcases List.mem_append.mp hx with h0 | hF
      · rcases hm0 x h0 with rfl | rfl | h1 <;> simp [L, *]
      · simp [L, hmF x hF])
    (fun x hx => by
      rw [hsupL, List.mem_append]
      simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (h1 | hF) | rfl | rfl
      · exact Or.inl (hc0 x (Or.inr (Or.inr h1)))
      · exact Or.inr (hcF x hF)
      · exact Or.inl (hc0 x (Or.inl rfl))
      · exact Or.inl (hc0 x (Or.inr (Or.inl rfl))))
    hmU hcU hmAB hcAB

/-- **Case 3: `D_free = F1 ⊔ F2` → `pF1 — s1 — p1 — s2 — pF2 — d1 — pU — d2 — pAB` (Module #355).** -/
theorem hamPath_both_dom_C1_U_Dfree_2cliques {G : SimpleGraph V}
    {s1 s2 u1 u2 f11 f12 f21 f22 d1 d2 w1 w2 : V} (hs12 : s1 ≠ s2)
    {C1 F1 F2 S_U AB : Finset V}
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnF1 : s1 ∉ F1 ∧ s2 ∉ F1) (hnF2 : s1 ∉ F2 ∧ s2 ∉ F2)
    (hnU : s1 ∉ S_U ∧ s2 ∉ S_U) (hnAB : s1 ∉ AB ∧ s2 ∉ AB)
    (hdF12 : Disjoint F1 F2)
    (hdC1F1 : Disjoint C1 F1) (hdC1F2 : Disjoint C1 F2)
    (hdC1U : Disjoint C1 S_U) (hdC1AB : Disjoint C1 AB)
    (hdF1U : Disjoint F1 S_U) (hdF2U : Disjoint F2 S_U)
    (hdF1AB : Disjoint F1 AB) (hdF2AB : Disjoint F2 AB)
    (hdUAB : Disjoint S_U AB)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ F1 ∨ x ∈ F2 ∨ x ∈ S_U ∨ x ∈ AB)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2C1 : ∀ x ∈ C1, G.Adj s2 x)
    (hf12s1 : G.Adj f12 s1) (hs2f21 : G.Adj s2 f21) (hf22d1 : G.Adj f22 d1) (hd2w1 : G.Adj d2 w1)
    (p1 : G.Walk u1 u2) (pF1 : G.Walk f11 f12) (pF2 : G.Walk f21 f22)
    (pU : G.Walk d1 d2) (pAB : G.Walk w1 w2)
    (hn1 : p1.support.Nodup) (hnF1_nd : pF1.support.Nodup) (hnF2_nd : pF2.support.Nodup)
    (hnU_nd : pU.support.Nodup) (hnAB_nd : pAB.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ C1) (hc1 : ∀ x ∈ C1, x ∈ p1.support)
    (hmF1 : ∀ x ∈ pF1.support, x ∈ F1) (hcF1 : ∀ x ∈ F1, x ∈ pF1.support)
    (hmF2 : ∀ x ∈ pF2.support, x ∈ F2) (hcF2 : ∀ x ∈ F2, x ∈ pF2.support)
    (hmU : ∀ x ∈ pU.support, x ∈ S_U) (hcU : ∀ x ∈ S_U, x ∈ pU.support)
    (hmAB : ∀ x ∈ pAB.support, x ∈ AB) (hcAB : ∀ x ∈ AB, x ∈ pAB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  obtain ⟨p0, hn0, hm0, hc0⟩ :=
    build_s1_p1_s2 hs12 hnC1 hdom1C1 hdom2C1 p1 hn1 hm1 hc1
  let pL : G.Walk f11 f22 := pF1.append (Walk.cons hf12s1 (p0.append (Walk.cons hs2f21 pF2)))
  have hsupL : pL.support = pF1.support ++ p0.support ++ pF2.support := by
    simp only [pL, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
  have hnL : pL.support.Nodup := by
    rw [hsupL]
    have h1 := hd_all (fun x hx hF2 => by
      rcases hm0 x hx with rfl | rfl | h1
      · exact hnF2.1 (hmF2 _ hF2)
      · exact hnF2.2 (hmF2 _ hF2)
      · exact Finset.disjoint_left.mp hdC1F2 h1 (hmF2 x hF2)) hn0 hnF2_nd
    have h2 := hd_all (fun x hx h => by
      have hxF1 := hmF1 x hx
      rcases List.mem_append.mp h with h0 | hF2
      · rcases hm0 x h0 with rfl | rfl | h1
        · exact hnF1.1 hxF1
        · exact hnF1.2 hxF1
        · exact Finset.disjoint_left.mp hdC1F1 h1 hxF1
      · exact Finset.disjoint_left.mp hdF12 hxF1 (hmF2 x hF2)) hnF1_nd h1
    simpa only [List.append_assoc] using h2
  let L : Finset V := C1 ∪ F1 ∪ F2 ∪ {s1, s2}
  have hLU : Disjoint L S_U := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with ((h | h) | h) | rfl | rfl
    · exact Finset.disjoint_left.mp hdC1U h h2
    · exact Finset.disjoint_left.mp hdF1U h h2
    · exact Finset.disjoint_left.mp hdF2U h h2
    · exact hnU.1 h2
    · exact hnU.2 h2
  have hLR : Disjoint L AB := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with ((h | h) | h) | rfl | rfl
    · exact Finset.disjoint_left.mp hdC1AB h h2
    · exact Finset.disjoint_left.mp hdF1AB h h2
    · exact Finset.disjoint_left.mp hdF2AB h h2
    · exact hnAB.1 h2
    · exact hnAB.2 h2
  exact hamPath_three_chain_splice hf22d1 hd2w1 hLU hLR hdUAB
    (fun x => by
      rcases hcover x with rfl | rfl | h1 | hF1 | hF2 | hU | hAB
      · exact Or.inl (by simp [L])
      · exact Or.inl (by simp [L])
      · exact Or.inl (by simp [L, h1])
      · exact Or.inl (by simp [L, hF1])
      · exact Or.inl (by simp [L, hF2])
      · exact Or.inr (Or.inl hU)
      · exact Or.inr (Or.inr hAB))
    pL pU pAB hnL hnU_nd hnAB_nd
    (fun x hx => by
      rw [hsupL] at hx
      simp only [List.append_assoc, List.mem_append] at hx
      rcases hx with hF1 | h0 | hF2
      · simp [L, hmF1 x hF1]
      · rcases hm0 x h0 with rfl | rfl | h1 <;> simp [L, *]
      · simp [L, hmF2 x hF2])
    (fun x hx => by
      rw [hsupL]
      simp only [List.append_assoc, List.mem_append]
      simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ((h1 | hF1) | hF2) | rfl | rfl
      · exact Or.inr (Or.inl (hc0 x (Or.inr (Or.inr h1))))
      · exact Or.inl (hcF1 x hF1)
      · exact Or.inr (Or.inr (hcF2 x hF2))
      · exact Or.inr (Or.inl (hc0 x (Or.inl rfl)))
      · exact Or.inr (Or.inl (hc0 x (Or.inr (Or.inl rfl)))))
    hmU hcU hmAB hcAB

end ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomUFull
