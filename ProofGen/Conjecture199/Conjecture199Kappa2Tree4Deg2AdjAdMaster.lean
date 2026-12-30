import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjAdClose
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjNoChord
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjFullMaster

/-!
# WOWII Conjecture 199 — A.1: Complete 8-Edge `{x0, y0}–{s1, s2, b, c}` Master Under `G.Adj a d` (Module #359)

Adds the 6th and final new reroute **`hamPath_deg2_adj_ad_x0s2`**:
  **`pB.rev — d — a — pA.rev — x0 — s2 — c — pM.rev — b — s1 — v`**
and combines ALL `2 × 4 = 8` edges between `{x0, y0}` and `{s1, s2, b, c}`
into a **single theorem `hamPath_deg2_adj_ad_8edge_master`**:

Whenever `G.Adj a d` holds on `p = pA — a — s1 — b — pM — c — s2 — d — pB`,
**EITHER `G` unconditionally has a Hamiltonian path**, **OR** **`{x0, y0}` has
ZERO edges to `{s1, s2, b, c}`!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAdMaster

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjNoChord
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjFullMaster
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAdClose

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **6. `a ~ d ∧ x0 ~ s2`: `pB.rev — d — a — pA.rev — x0 — s2 — c — pM.rev — b — s1 — v` (Module #359).** -/
theorem hamPath_deg2_adj_ad_x0s2 {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hbs1 : G.Adj b s1) (hs2c : G.Adj s2 c)
    (had : G.Adj a d) (hx0s2 : G.Adj x0 s2)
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
  let P1 : G.Walk x0 y0 := pA.append (Walk.cons had pB)
  have hsup1 : P1.support = pA.support ++ pB.support := by
    simp only [P1, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hn1 : P1.support.Nodup := by rw [hsup1]; exact hd_all hdisjAB hndA hndB
  let P1r : G.Walk y0 x0 := P1.reverse
  have hn1r : P1r.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hn1
  have hm1r : ∀ x, x ∈ P1r.support ↔ x ∈ pA.support ∨ x ∈ pB.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse, hsup1, List.mem_append]
  let P2 : G.Walk s2 v :=
    Walk.cons hs2c (pM.reverse.append (Walk.cons hbs1 (Walk.cons hvs1 Walk.nil)))
  have hsup2 : P2.support = [s2] ++ pM.support.reverse ++ [s1, v] := by
    simp only [P2, Walk.support_cons, Walk.support_append, Walk.support_reverse,
      Walk.support_nil, List.append_assoc]
    simp
  have hn2 : ([s2] ++ pM.support.reverse ++ [s1, v]).Nodup := by
    have h1 := hd_all (fun x hx ht => by
      have hxM := List.mem_reverse.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> [exact hs1_not.2.1 hxM; exact hv_not.2.1 hxM])
      (List.nodup_reverse.mpr hndM)
      (List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1], List.nodup_singleton v⟩)
    have h2 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hM | ht
      · exact hs2_not.2.1 (List.mem_reverse.mp hM)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with h' | h'
        · exact hs12.symm h'
        · exact G.ne_of_adj hvs2 h') (List.nodup_singleton s2) h1
    simpa only [List.append_assoc] using h2
  let q : G.Walk y0 v := P1r.append (Walk.cons hx0s2 P2)
  have hsup : q.support = P1r.support ++ P2.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hnd : (P1r.support ++ P2.support).Nodup :=
    hd_all (fun x hx1 hx2 => by
      rw [hsup2] at hx2
      simp only [List.append_assoc, List.mem_append, List.mem_reverse,
        List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases (hm1r x).mp hx1 with hA | hB
      · rcases hx2 with rfl | hM | rfl | rfl <;>
          [exact hs2_not.1 hA; exact hdisjAM x hA hM; exact hs1_not.1 hA; exact hv_not.1 hA]
      · rcases hx2 with rfl | hM | rfl | rfl <;>
          [exact hs2_not.2.2 hB; exact hdisjMB x hM hB; exact hs1_not.2.2 hB; exact hv_not.2.2 hB])
      hn1r (by rw [hsup2]; exact hn2)
  refine ⟨y0, v, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.mem_append, hm1r, hsup2, List.append_assoc, List.mem_reverse,
      List.mem_cons, List.not_mem_nil, or_false]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **ALL `2 × 4 = 8` edges `{x0, y0}–{s1, s2, b, c}` closed under `G.Adj a d` (Module #359)!** -/
theorem hamPath_deg2_adj_ad_8edge_master {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (has1 : G.Adj a s1) (hbs1 : G.Adj b s1)
    (hs2c : G.Adj s2 c) (hs2d : G.Adj s2 d)
    (had : G.Adj a d)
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
    (¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2 ∧ ¬ G.Adj x0 b ∧ ¬ G.Adj x0 c ∧
     ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2 ∧ ¬ G.Adj y0 b ∧ ¬ G.Adj y0 c) := by
  by_cases h1 : G.Adj x0 s1
  · exact Or.inl (hamPath_deg2_adj_ad_x0s1 hvs1 hvs2.symm hs2c had h1
      pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
  · by_cases h2 : G.Adj x0 s2
    · exact Or.inl (hamPath_deg2_adj_ad_x0s2 hvs1 hvs2 hbs1 hs2c had h2
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
    · by_cases h3 : G.Adj x0 b
      · exact Or.inl (hamPath_deg2_adj_ad_x0b hvs1.symm hvs2 hs2c.symm had h3
          pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
      · by_cases h4 : G.Adj x0 c
        · exact Or.inl (hamPath_of_deg2_adj_reroute_cx0 hvs1 hvs2.symm has1 hs2d h4.symm
            pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
        · by_cases h5 : G.Adj y0 s1
          · exact Or.inl (hamPath_deg2_adj_ad_y0s1 hvs1 hvs2 hbs1.symm hs2c.symm had h5
              pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
          · by_cases h6 : G.Adj y0 s2
            · exact Or.inl (hamPath_deg2_adj_ad_y0s2 hvs1.symm hvs2 hbs1.symm had h6
                pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
            · by_cases h7 : G.Adj y0 b
              · exact Or.inl (hamPath_of_deg2_adj_reroute_ad_y0b hvs1.symm hvs2 hs2c.symm had h7
                  pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
              · by_cases h8 : G.Adj y0 c
                · exact Or.inl (hamPath_deg2_adj_ad_y0c hvs1 hvs2.symm hbs1 had h8
                    pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
                · exact Or.inr ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAdMaster
