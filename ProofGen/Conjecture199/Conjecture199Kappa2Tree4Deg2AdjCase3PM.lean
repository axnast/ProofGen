import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjCase4Close

/-!
# WOWII Conjecture 199 — A.1: Case 3 (`a~d`) Kills ALL Edges From `{x0, y0}` to `pM` (Module #377)

In residual **Case 3 (`G.Adj a d`)** of `#375` (`hamPath_deg2_adj_3CASE_MASTER`),
**ANY** chord from `x0` or `y0` to **ANY** vertex of `pM` (endpoint OR internal!)
immediately yields a **100% unconditional Hamiltonian path of `G`**:

1. **`hamPath_deg2_adj_ad_x0_pM`**:
   For ANY split `pM = (b — pM1 — zm) — (z — pM2 — c)` with **`G.Adj x0 z`**:
     **`y0 — pB.rev — d — a — pA.rev — x0 — z — pM2 — c — s2 — v — s1 — b — pM1 — zm`**
   closes ALL of `G` unconditionally!
2. **`hamPath_deg2_adj_ad_y0_pM`**:
   For ANY split `pM = (b — pM1 — z) — (zp — pM2 — c)` with **`G.Adj y0 z`**:
     **`x0 — pA — a — d — pB — y0 — z — pM1.rev — b — s1 — v — s2 — c — pM2.rev — zp`**
   closes ALL of `G` unconditionally!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase3PM

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **1. Case 3 (`a~d`) + `x0 ~ z` for ANY internal vertex `z` of `pM` (Module #377):**
`pB.rev — d — a — pA.rev — x0 — z — pM2 — c — s2 — v — s1 — b — pM1 — zm`. -/
theorem hamPath_deg2_adj_ad_x0_pM {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b zm z c d : V}
    (had : G.Adj d a) (hx0z : G.Adj x0 z)
    (hcs2 : G.Adj c s2) (hs2v : G.Adj s2 v) (hvs1 : G.Adj v s1) (hs1b : G.Adj s1 b)
    (pA : G.Walk x0 a) (pM1 : G.Walk b zm) (pM2 : G.Walk z c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hnd1 : pM1.support.Nodup)
    (hnd2 : pM2.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2)
    (hdisj12 : ∀ x ∈ pM1.support, x ∉ pM2.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjA1 : ∀ x ∈ pA.support, x ∉ pM1.support)
    (hdisjA2 : ∀ x ∈ pA.support, x ∉ pM2.support)
    (hdisjB1 : ∀ x ∈ pB.support, x ∉ pM1.support)
    (hdisjB2 : ∀ x ∈ pB.support, x ∉ pM2.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM1.support ∧ s1 ∉ pM2.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM1.support ∧ s2 ∉ pM2.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM1.support ∧ v ∉ pM2.support ∧ v ∉ pB.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM1.support ∨ x ∈ pM2.support ∨ x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let pAr : G.Walk a x0 := pA.reverse
  let pBr : G.Walk y0 d := pB.reverse
  have hnAr : pAr.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndA
  have hnBr : pBr.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndB
  have hmAr : ∀ x, x ∈ pAr.support ↔ x ∈ pA.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  have hmBr : ∀ x, x ∈ pBr.support ↔ x ∈ pB.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  let q : G.Walk y0 zm :=
    pBr.append (Walk.cons had (pAr.append (Walk.cons hx0z
      (pM2.append (Walk.cons hcs2 (Walk.cons hs2v (Walk.cons hvs1 (Walk.cons hs1b pM1))))))))
  have hsup : q.support =
      pBr.support ++ pAr.support ++ pM2.support ++ [s2, v, s1] ++ pM1.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s2, v, s1] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hs2v, hs12.symm],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1], List.nodup_singleton s1⟩⟩
  have hnd : (pBr.support ++ pAr.support ++ pM2.support ++ [s2, v, s1] ++ pM1.support).Nodup := by
    have h1 := hd_all (fun x hx h1' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        [exact hs2_not.2.1 h1'; exact hv_not.2.1 h1'; exact hs1_not.2.1 h1']) hnd_mid hnd1
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hm | h1'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs2_not.2.2.1 hx; exact hv_not.2.2.1 hx; exact hs1_not.2.2.1 hx]
      · exact hdisj12 x h1' hx) hnd2 h1
    have h3 := hd_all (fun x hx h => by
      have hxA := (hmAr x).mp hx
      rcases List.mem_append.mp h with h2' | h'
      · exact hdisjA2 x hxA h2'
      · rcases List.mem_append.mp h' with hm | h1'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;>
            [exact hs2_not.1 hxA; exact hv_not.1 hxA; exact hs1_not.1 hxA]
        · exact hdisjA1 x hxA h1') hnAr h2
    have h4 := hd_all (fun x hx h => by
      have hxB := (hmBr x).mp hx
      rcases List.mem_append.mp h with hA | h'
      · exact hdisjAB x ((hmAr x).mp hA) hxB
      · rcases List.mem_append.mp h' with h2' | h''
        · exact hdisjB2 x hxB h2'
        · rcases List.mem_append.mp h'' with hm | h1'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl <;>
              [exact hs2_not.2.2.2 hxB; exact hv_not.2.2.2 hxB; exact hs1_not.2.2.2 hxB]
          · exact hdisjB1 x hxB h1') hnBr h3
    simpa only [List.append_assoc] using h4
  refine ⟨y0, zm, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | h1' | h2' | hB <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **2. Symmetric: Case 3 (`a~d`) + `y0 ~ z` for ANY internal vertex `z` of `pM` (Module #377):**
`x0 — pA — a — d — pB — y0 — z — pM1.rev — b — s1 — v — s2 — c — pM2.rev — zp`. -/
theorem hamPath_deg2_adj_ad_y0_pM {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b z zp c d : V}
    (had : G.Adj a d) (hy0z : G.Adj y0 z)
    (hbs1 : G.Adj b s1) (hs1v : G.Adj s1 v) (hvs2 : G.Adj v s2) (hs2c : G.Adj s2 c)
    (pA : G.Walk x0 a) (pM1 : G.Walk b z) (pM2 : G.Walk zp c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hnd1 : pM1.support.Nodup)
    (hnd2 : pM2.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2)
    (hdisj12 : ∀ x ∈ pM1.support, x ∉ pM2.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjA1 : ∀ x ∈ pA.support, x ∉ pM1.support)
    (hdisjA2 : ∀ x ∈ pA.support, x ∉ pM2.support)
    (hdisjB1 : ∀ x ∈ pB.support, x ∉ pM1.support)
    (hdisjB2 : ∀ x ∈ pB.support, x ∉ pM2.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM1.support ∧ s1 ∉ pM2.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM1.support ∧ s2 ∉ pM2.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM1.support ∧ v ∉ pM2.support ∧ v ∉ pB.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM1.support ∨ x ∈ pM2.support ∨ x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let pM1r : G.Walk z b := pM1.reverse
  let pM2r : G.Walk c zp := pM2.reverse
  have hn1r : pM1r.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hnd1
  have hn2r : pM2r.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hnd2
  have hm1r : ∀ x, x ∈ pM1r.support ↔ x ∈ pM1.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  have hm2r : ∀ x, x ∈ pM2r.support ↔ x ∈ pM2.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  let q : G.Walk x0 zp :=
    pA.append (Walk.cons had (pB.append (Walk.cons hy0z
      (pM1r.append (Walk.cons hbs1 (Walk.cons hs1v (Walk.cons hvs2 (Walk.cons hs2c pM2r))))))))
  have hsup : q.support =
      pA.support ++ pB.support ++ pM1r.support ++ [s1, v, s2] ++ pM2r.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, v, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hs1v, hs12],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2], List.nodup_singleton s2⟩⟩
  have hnd : (pA.support ++ pB.support ++ pM1r.support ++ [s1, v, s2] ++ pM2r.support).Nodup := by
    have h1 := hd_all (fun x hx h2' => by
      have hx2 := (hm2r x).mp h2'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        [exact hs1_not.2.2.1 hx2; exact hv_not.2.2.1 hx2; exact hs2_not.2.2.1 hx2]) hnd_mid hn2r
    have h2 := hd_all (fun x hx h => by
      have hx1 := (hm1r x).mp hx
      rcases List.mem_append.mp h with hm | h2'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs1_not.2.1 hx1; exact hv_not.2.1 hx1; exact hs2_not.2.1 hx1]
      · exact hdisj12 x hx1 ((hm2r x).mp h2')) hn1r h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with h1' | h'
      · exact hdisjB1 x hx ((hm1r x).mp h1')
      · rcases List.mem_append.mp h' with hm | h2'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;>
            [exact hs1_not.2.2.2 hx; exact hv_not.2.2.2 hx; exact hs2_not.2.2.2 hx]
        · exact hdisjB2 x hx ((hm2r x).mp h2')) hndB h2
    have h4 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hB | h'
      · exact hdisjAB x hx hB
      · rcases List.mem_append.mp h' with h1' | h''
        · exact hdisjA1 x hx ((hm1r x).mp h1')
        · rcases List.mem_append.mp h'' with hm | h2'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl <;>
              [exact hs1_not.1 hx; exact hv_not.1 hx; exact hs2_not.1 hx]
          · exact hdisjA2 x hx ((hm2r x).mp h2')) hndA h3
    simpa only [List.append_assoc] using h4
  refine ⟨x0, zp, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | h1' | h2' | hB <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase3PM
