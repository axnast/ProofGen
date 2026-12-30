import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjCloseAll

/-!
# WOWII Conjecture 199 — A.1: Zero-Extra-Chord `x0 ~ d` & `y0 ~ a` Closers (Module #367)

Two **brand-new unconditional single-chord global closers** on
`p = pA — a — s1 — b — pM — c — s2 — d — pB` (`N(v) = {s1, s2}`, `G.Adj s1 s2`):

1. **`hamPath_deg2_adj_x0d`** (**ZERO extra hypotheses!**):
     **`b — pM — c — s2 — v — s1 — a — pA.rev — x0 — d — pB`**
   closes ALL of `G` unconditionally whenever **`G.Adj x0 d`** holds!
2. **`hamPath_deg2_adj_y0a`** (**ZERO extra hypotheses!**):
     **`c — pM.rev — b — s1 — v — s2 — d — pB — y0 — a — pA.rev`**
   closes ALL of `G` unconditionally whenever **`G.Adj y0 a`** holds!
3. **`hamPath_deg2_adj_x0d_y0a_dispatch`**:
   Combines **`#350`** (`a~c`, `b~d`, `c~x0`, `y0~b`, `y0~x0`, `a~b ∧ c~y0`, `c~d ∧ x0~b`)
   with (1)–(2) above (**9 total explicit closing patterns!**) into one theorem!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjEndsClose

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCloseAll

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **1. `x0 ~ d`: `b — pM — c — s2 — v — s1 — a — pA.rev — x0 — d — pB` (Module #367).** -/
theorem hamPath_deg2_adj_x0d {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj v s1) (hvs2 : G.Adj s2 v)
    (hs1a : G.Adj s1 a) (hcs2 : G.Adj c s2) (hx0d : G.Adj x0 d)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let pAr : G.Walk a x0 := pA.reverse
  have hnAr : pAr.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndA
  have hmAr : ∀ x, x ∈ pAr.support ↔ x ∈ pA.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  let q : G.Walk b y0 :=
    pM.append (Walk.cons hcs2 (Walk.cons hvs2 (Walk.cons hvs1 (Walk.cons hs1a
      (pAr.append (Walk.cons hx0d pB))))))
  have hsup : q.support = pM.support ++ [s2, v, s1] ++ pAr.support ++ pB.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s2, v, s1] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1], List.nodup_singleton s1⟩⟩
  have hnd : (pM.support ++ [s2, v, s1] ++ pAr.support ++ pB.support).Nodup := by
    have h1 := hd_all (fun x hx hB => hdisjAB x ((hmAr x).mp hx) hB) hnAr hndB
    have h2 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hA | hB
      · have hxA := (hmAr x).mp hA
        rcases hx with rfl | rfl | rfl <;>
          [exact hs2_not.1 hxA; exact hv_not.1 hxA; exact hs1_not.1 hxA]
      · rcases hx with rfl | rfl | rfl <;>
          [exact hs2_not.2.2 hB; exact hv_not.2.2 hB; exact hs1_not.2.2 hB]) hnd_mid h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hm | h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs2_not.2.1 hx; exact hv_not.2.1 hx; exact hs1_not.2.1 hx]
      · rcases List.mem_append.mp h' with hA | hB
        · exact hdisjAM x ((hmAr x).mp hA) hx
        · exact hdisjMB x hx hB) hndM h2
    simpa only [List.append_assoc] using h3
  refine ⟨b, y0, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [hmAr, *]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **2. `y0 ~ a`: `c — pM.rev — b — s1 — v — s2 — d — pB — y0 — a — pA.rev` (Module #367).** -/
theorem hamPath_deg2_adj_y0a {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (hbs1 : G.Adj b s1) (hs2d : G.Adj s2 d) (hy0a : G.Adj y0 a)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let pMr : G.Walk c b := pM.reverse
  let pAr : G.Walk a x0 := pA.reverse
  have hnMr : pMr.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndM
  have hnAr : pAr.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndA
  have hmMr : ∀ x, x ∈ pMr.support ↔ x ∈ pM.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  have hmAr : ∀ x, x ∈ pAr.support ↔ x ∈ pA.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  let q : G.Walk c x0 :=
    pMr.append (Walk.cons hbs1 (Walk.cons hvs1 (Walk.cons hvs2 (Walk.cons hs2d
      (pB.append (Walk.cons hy0a pAr))))))
  have hsup : q.support = pMr.support ++ [s1, v, s2] ++ pB.support ++ pAr.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, v, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2], List.nodup_singleton s2⟩⟩
  have hnd : (pMr.support ++ [s1, v, s2] ++ pB.support ++ pAr.support).Nodup := by
    have h1 := hd_all (fun x hx hA => hdisjAB x ((hmAr x).mp hA) hx) hndB hnAr
    have h2 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hB | hA
      · rcases hx with rfl | rfl | rfl <;>
          [exact hs1_not.2.2 hB; exact hv_not.2.2 hB; exact hs2_not.2.2 hB]
      · have hxA := (hmAr x).mp hA
        rcases hx with rfl | rfl | rfl <;>
          [exact hs1_not.1 hxA; exact hv_not.1 hxA; exact hs2_not.1 hxA]) hnd_mid h1
    have h3 := hd_all (fun x hx h => by
      have hxM := (hmMr x).mp hx
      rcases List.mem_append.mp h with hm | h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs1_not.2.1 hxM; exact hv_not.2.1 hxM; exact hs2_not.2.1 hxM]
      · rcases List.mem_append.mp h' with hB | hA
        · exact hdisjMB x hxM hB
        · exact hdisjAM x ((hmAr x).mp hA) hxM) hnMr h2
    simpa only [List.append_assoc] using h3
  refine ⟨c, x0, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [hmMr, hmAr, *]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **3. Unified 9-pattern dispatcher (Module #367):**
Combines `#350` (7 patterns) + `x0 ~ d` + `y0 ~ a`! -/
theorem hamPath_deg2_adj_x0d_y0a_dispatch {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 x0 y0 a b c d : V}
    (hs12_adj : G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (has1 : G.Adj a s1) (hbs1 : G.Adj b s1)
    (hs2c : G.Adj s2 c) (hs2d : G.Adj s2 d)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    (∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian) ∨
    (¬ G.Adj a c ∧ ¬ G.Adj b d ∧ ¬ G.Adj c x0 ∧ ¬ G.Adj y0 b ∧ ¬ G.Adj y0 x0 ∧
      ¬ G.Adj x0 d ∧ ¬ G.Adj y0 a ∧
      ¬ (G.Adj a b ∧ G.Adj c y0) ∧ ¬ (G.Adj c d ∧ G.Adj x0 b) ∧
      (¬ G.Adj s2 a ∧ ¬ G.Adj s1 d ∧ ¬ G.Adj a d →
        (G.Adj s2 b ∨ G.Adj a b) ∧ (G.Adj s1 c ∨ G.Adj c d))) := by
  by_cases hx0d : G.Adj x0 d
  · exact Or.inl (hamPath_deg2_adj_x0d hvs1.symm hvs2.symm has1.symm hs2c.symm hx0d
      pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
  · by_cases hy0a : G.Adj y0 a
    · exact Or.inl (hamPath_deg2_adj_y0a hvs1 hvs2 hbs1 hs2d hy0a
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
    · rcases hamPath_of_deg2_adj_ALL_dispatch htree hs12_adj hvs1 hvs2 has1 hbs1 hs2c hs2d
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov with
          hham | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      · exact Or.inl hham
      · exact Or.inr ⟨h1, h2, h3, h4, h5, hx0d, hy0a, h6, h7, h8⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjEndsClose
