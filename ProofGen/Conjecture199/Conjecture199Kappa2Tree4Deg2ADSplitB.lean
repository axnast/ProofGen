import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2BowtieKill

/-!
# WOWII Conjecture 199 — A.1: General `AD = pL — d — pR` Bridge Closure for ALL `|AD| ≥ 3` (Module #327)

Generalizes **Module #326** from `|AD| = 5` to **arbitrarily large `AD` and `B`**!

Whenever `V = {v, s1, s2} ∪ AD ∪ B` (pairwise disjoint), `s1` dominates `AD`,
`d ∈ AD` satisfies `G.Adj d s2`, `AD` decomposes as `pL ++ [d] ++ pR` (where
`pL` starts at `a1`, ends at `uL ~ d`; `pR` starts at `uR ~ d`, ends at `c2`),
`B` admits a spanning path `pB` (`b1` to `b2`), and **`a1 ~ b1 ∧ b2 ~ c2`**
(automatic by **#268** whenever `a1, c2 ∈ A`!):

  **`v — s1 — pL.rev — pB — pR.rev — d — s2`**

is an **explicit unconditional Hamiltonian path of ALL of `G`** — requiring
**ZERO chords** inside `AD`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2ADSplitB

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Unconditional `v — s1 — pL.rev — pB — pR.rev — d — s2` for ALL `|AD| ≥ 3` (Module #327).** -/
theorem hamPath_of_deg2_AD_split_bridge_B {G : SimpleGraph V}
    {v s1 s2 a1 uL d uR c2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {AD B : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hv2 : v ∉ B) (hs12_m : s1 ∉ B) (hs22 : s2 ∉ B)
    (hdisj : Disjoint AD B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD ∨ x ∈ B)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x) (hds2 : G.Adj d s2)
    (hd_in : d ∈ AD) (hd_uR : G.Adj d uR)
    (ha1b1 : G.Adj a1 b1) (hb2c2 : G.Adj b2 c2)
    (pL : G.Walk a1 uL) (pR : G.Walk uR c2) (pB : G.Walk b1 b2)
    (hnL : pL.support.Nodup) (hnR : pR.support.Nodup) (hnB : pB.support.Nodup)
    (hLR : ∀ x ∈ pL.support, x ∉ pR.support)
    (hdL : d ∉ pL.support) (hdR : d ∉ pR.support)
    (hmL : ∀ x ∈ pL.support, x ∈ AD) (hmR : ∀ x ∈ pR.support, x ∈ AD)
    (hmB : ∀ x ∈ pB.support, x ∈ B)
    (hcAD : ∀ x ∈ AD, x = d ∨ x ∈ pL.support ∨ x ∈ pR.support)
    (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  have hs1uL : G.Adj s1 uL := hdom1 uL (hmL uL pL.end_mem_support)
  let q : G.Walk v s2 :=
    Walk.cons hvs1.symm (Walk.cons hs1uL
      (pL.reverse.append (Walk.cons ha1b1
        (pB.append (Walk.cons hb2c2
          (pR.reverse.append (Walk.cons hd_uR.symm (Walk.cons hds2 Walk.nil))))))))
  have hsup : q.support =
      [v, s1] ++ pL.support.reverse ++ pB.support ++ pR.support.reverse ++ [d, s2] := by
    simp only [q, Walk.support_cons, Walk.support_append, Walk.support_reverse,
      Walk.support_nil, List.tail_cons, List.append_assoc]
    simp
  have hnd_all :
      ([v, s1] ++ pL.support.reverse ++ pB.support ++ pR.support.reverse ++ [d, s2]).Nodup := by
    have h1 := hd_all (fun x hx h => by
      have hxR := hmR x (List.mem_reverse.mp hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hdR (List.mem_reverse.mp hx)
      · exact hs21 hxR)
      (List.nodup_reverse.mpr hnR)
      (List.nodup_cons.mpr ⟨by simp [show d ≠ s2 from fun h => hs21 (h ▸ hd_in)],
        List.nodup_singleton s2⟩)
    have h2 := hd_all (fun x hx h => by
      have hxB := hmB x hx
      rcases List.mem_append.mp h with hR | ht
      · exact Finset.disjoint_left.mp hdisj (hmR x (List.mem_reverse.mp hR)) hxB
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj hd_in hxB
        · exact hs22 hxB) hnB h1
    have h3 := hd_all (fun x hx h => by
      have hxL := List.mem_reverse.mp hx
      have hxAD := hmL x hxL
      rcases List.mem_append.mp h with hB | h'
      · exact Finset.disjoint_left.mp hdisj hxAD (hmB x hB)
      · rcases List.mem_append.mp h' with hR | ht
        · exact hLR x hxL (List.mem_reverse.mp hR)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hdL hxL
          · exact hs21 hxAD) (List.nodup_reverse.mpr hnL) h2
    have h4 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hL | h'
      · have hxAD := hmL x (List.mem_reverse.mp hL)
        rcases hx with rfl | rfl <;> [exact hv1 hxAD; exact hs11 hxAD]
      · rcases List.mem_append.mp h' with hB | h''
        · have hxB := hmB x hB
          rcases hx with rfl | rfl <;> [exact hv2 hxB; exact hs12_m hxB]
        · rcases List.mem_append.mp h'' with hR | ht
          · have hxAD := hmR x (List.mem_reverse.mp hR)
            rcases hx with rfl | rfl <;> [exact hv1 hxAD; exact hs11 hxAD]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases hx with rfl | rfl <;> rcases ht with rfl | rfl
            · exact hv1 hd_in
            · exact (G.ne_of_adj hvs2).symm rfl
            · exact hs11 hd_in
            · exact hs12 rfl)
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h3
    simpa only [List.append_assoc] using h4
  refine ⟨v, s2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | hAD | hB
    · simp
    · simp
    · simp
    · rcases hcAD x hAD with rfl | hL | hR
      · simp
      · exact Or.inr (Or.inl (List.mem_reverse.mpr hL))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_reverse.mpr hR))))
    · exact Or.inr (Or.inr (Or.inl (hcB x hB)))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2ADSplitB
