import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Radius3

/-!
# WOWII Conjecture 199 — A.1: Pósa Rotation on `pA` and `pB` for `|C1| = 1, G.Adj s1 s2` (Module #379)

General reusable endpoint-rotation lemmas on the outer segments `pA` and `pB` of
`p = pA — a — s1 — b — pM — c — s2 — d — pB`:

1. **`posa_rotate_left`**:
   Given disjoint nodup paths `p1 : G.Walk x0 zm` and `p2 : G.Walk z a` with chord `G.Adj x0 z`,
   returns **`q = p1.reverse — x0 — z — p2 : G.Walk zm a`** which is nodup and has the
   **exact same vertex set** as `p1.support ++ p2.support`!
2. **`posa_rotate_right`**:
   Symmetric: given disjoint nodup paths `p1 : G.Walk d z` and `p2 : G.Walk zp y0`
   with chord `G.Adj z y0`, returns **`q = p1 — z — y0 — p2.reverse : G.Walk d zp`**
   which is nodup and has the **exact same vertex set** as `p1.support ++ p2.support`!
3. **`deg2_case3_posa_forbids_zm`**:
   In Case 3 (`G.Adj a d`), for ANY split `pA = p1 — zm — z — p2 — a` with `G.Adj x0 z`,
   **`zm` has NO edge to `{s1, s2, b, c, d, y0}`** (else `posa_rotate_left` + `#359/#367/#374`
   closes all of `G` unconditionally)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjPosa

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAdMaster
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjEndsClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjBatch

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **1. Pósa rotation on `pA` (Module #379).** -/
theorem posa_rotate_left {G : SimpleGraph V}
    {x0 zm z a : V}
    (p1 : G.Walk x0 zm) (p2 : G.Walk z a)
    (hx0z : G.Adj x0 z)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hdisj : ∀ x ∈ p1.support, x ∉ p2.support) :
    ∃ q : G.Walk zm a, q.support.Nodup ∧
      ∀ x : V, x ∈ q.support ↔ x ∈ p1.support ∨ x ∈ p2.support := by
  let q : G.Walk zm a := p1.reverse.append (Walk.cons hx0z p2)
  have hsup : q.support = p1.reverse.support ++ p2.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hn1r : p1.reverse.support.Nodup := by
    rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hnd1
  refine ⟨q, ?_, ?_⟩
  · rw [hsup]
    exact hd_all (fun x hx h2 => hdisj x (by rw [Walk.support_reverse, List.mem_reverse] at hx; exact hx) h2)
      hn1r hnd2
  · intro x
    rw [hsup, List.mem_append, Walk.support_reverse, List.mem_reverse]

/-- **2. Pósa rotation on `pB` (Module #379).** -/
theorem posa_rotate_right {G : SimpleGraph V}
    {d z zp y0 : V}
    (p1 : G.Walk d z) (p2 : G.Walk zp y0)
    (hzy0 : G.Adj z y0)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hdisj : ∀ x ∈ p1.support, x ∉ p2.support) :
    ∃ q : G.Walk d zp, q.support.Nodup ∧
      ∀ x : V, x ∈ q.support ↔ x ∈ p1.support ∨ x ∈ p2.support := by
  let q : G.Walk d zp := p1.append (Walk.cons hzy0 p2.reverse)
  have hsup : q.support = p1.support ++ p2.reverse.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hn2r : p2.reverse.support.Nodup := by
    rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hnd2
  refine ⟨q, ?_, ?_⟩
  · rw [hsup]
    exact hd_all (fun x h1 hx => hdisj x h1 (by rw [Walk.support_reverse, List.mem_reverse] at hx; exact hx))
      hnd1 hn2r
  · intro x
    rw [hsup, List.mem_append, Walk.support_reverse, List.mem_reverse]

/-- **3. In Case 3 (`G.Adj a d`), any Pósa-rotated endpoint `zm` of `pA`
has NO edge to `{s1, s2, b, c, d, y0}` (Module #379).** -/
theorem deg2_case3_posa_forbids_zm {G : SimpleGraph V}
    {v s1 s2 x0 zm z y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (has1 : G.Adj a s1) (hbs1 : G.Adj b s1)
    (hs2c : G.Adj s2 c) (hs2d : G.Adj s2 d)
    (had : G.Adj a d) (hx0z : G.Adj x0 z)
    (p1 : G.Walk x0 zm) (p2 : G.Walk z a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2)
    (hdisj12 : ∀ x ∈ p1.support, x ∉ p2.support)
    (hdisjAM : ∀ x, x ∈ p1.support ∨ x ∈ p2.support → x ∉ pM.support)
    (hdisjAB : ∀ x, x ∈ p1.support ∨ x ∈ p2.support → x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ p1.support ∧ s1 ∉ p2.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ p1.support ∧ s2 ∉ p2.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ p1.support ∧ v ∉ p2.support ∧ v ∉ pM.support ∧ v ∉ pB.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ p1.support ∨ x ∈ p2.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    (∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian) ∨
    (¬ G.Adj zm s1 ∧ ¬ G.Adj zm s2 ∧ ¬ G.Adj zm b ∧ ¬ G.Adj zm c ∧
     ¬ G.Adj zm d ∧ ¬ G.Adj zm y0) := by
  obtain ⟨pA', hndA', hmA'⟩ := posa_rotate_left p1 p2 hx0z hnd1 hnd2 hdisj12
  have hAM' : ∀ x ∈ pA'.support, x ∉ pM.support := fun x hx => hdisjAM x ((hmA' x).mp hx)
  have hAB' : ∀ x ∈ pA'.support, x ∉ pB.support := fun x hx => hdisjAB x ((hmA' x).mp hx)
  have hs1' : s1 ∉ pA'.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support :=
    ⟨fun h => ((hmA' s1).mp h).elim hs1_not.1 hs1_not.2.1, hs1_not.2.2.1, hs1_not.2.2.2⟩
  have hs2' : s2 ∉ pA'.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support :=
    ⟨fun h => ((hmA' s2).mp h).elim hs2_not.1 hs2_not.2.1, hs2_not.2.2.1, hs2_not.2.2.2⟩
  have hv' : v ∉ pA'.support ∧ v ∉ pM.support ∧ v ∉ pB.support :=
    ⟨fun h => ((hmA' v).mp h).elim hv_not.1 hv_not.2.1, hv_not.2.2.1, hv_not.2.2.2⟩
  have hcov' : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA'.support ∨ x ∈ pM.support ∨ x ∈ pB.support := fun x => by
    rcases hcov x with h | h | h | h1 | h2 | hM | hB
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((hmA' x).mpr (Or.inl h1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((hmA' x).mpr (Or.inr h2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hM))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hB))))
  by_cases hzd : G.Adj zm d
  · exact Or.inl (hamPath_deg2_adj_x0d hvs1.symm hvs2 has1.symm hs2c.symm hzd
      pA' pM pB hndA' hndM hndB hs12 hAM' hAB' hdisjMB hs1' hs2' hv' hcov')
  · by_cases hzy : G.Adj zm y0
    · exact Or.inl (ProofGen.Conjecture199.Kappa2Tree4Deg2AdjRerouteSymm.hamPath_of_deg2_adj_reroute_y0x0
        hvs1 hvs2.symm has1 hs2c hzy.symm
        pA' pM pB hndA' hndM hndB hs12 hAM' hAB' hdisjMB hs1' hs2' hv' hcov')
    · rcases hamPath_deg2_adj_ad_8edge_master hvs1 hvs2 has1 hbs1 hs2c hs2d had
        pA' pM pB hndA' hndM hndB hs12 hAM' hAB' hdisjMB hs1' hs2' hv' hcov' with
          hham | ⟨h1, h2, h3, h4, _, _, _, _⟩
      · exact Or.inl hham
      · exact Or.inr ⟨h1, h2, h3, h4, hzd, hzy⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjPosa
