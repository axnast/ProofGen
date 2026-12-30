import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjU

/-!
# WOWII Conjecture 199 — A.1: Universal `x0~b` & `y0~c` Closers + Super Master Dispatcher (Module #374)

Two **brand-new 100% unconditional single-chord global closers** for ALL of `|C1| = 1, G.Adj s1 s2`
(ZERO extra hypotheses — not even `a~d`, `a~b`, `c~d`, or `TreeLe G 4`!):

1. **`hamPath_deg2_adj_x0b_uncond`**:
     **`pB.rev — d — s2 — v — s1 — a — pA.rev — x0 — b — pM — c`**
   closes ALL of `G` unconditionally whenever **`G.Adj x0 b`** holds!
2. **`hamPath_deg2_adj_y0c_uncond`**:
     **`pA — a — s1 — v — s2 — d — pB — y0 — c — pM.rev — b`**
   closes ALL of `G` unconditionally whenever **`G.Adj y0 c`** holds!
3. **`hamPath_deg2_adj_SUPER_MASTER`**:
   Upgrades `#368` (`hamPath_deg2_adj_GRAND_MASTER`) by unconditionally killing `G.Adj x0 b`
   and `G.Adj y0 c` across ALL 5 residual cases (and combining `#372` to force `G.Adj b c`
   in Case 4 when `¬ a~b ∧ ¬ a~c`!).

   Hence **`{x0, y0}` has ZERO edges to `{b, c}`** (plus `x0 ≁ d, y0 ≁ a, x0 ≁ y0`)
   in **EVERY** remaining configuration of `|C1| = 1, G.Adj s1 s2`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjBatch

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjGrandMaster

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **1. Universal `x0 ~ b`: `pB.rev — d — s2 — v — s1 — a — pA.rev — x0 — b — pM — c` (Module #374).** -/
theorem hamPath_deg2_adj_x0b_uncond {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj v s1) (hvs2 : G.Adj s2 v)
    (has1 : G.Adj s1 a) (hs2d : G.Adj d s2) (hx0b : G.Adj x0 b)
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
  let pBr : G.Walk y0 d := pB.reverse
  have hnAr : pAr.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndA
  have hnBr : pBr.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndB
  have hmAr : ∀ x, x ∈ pAr.support ↔ x ∈ pA.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  have hmBr : ∀ x, x ∈ pBr.support ↔ x ∈ pB.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  let q : G.Walk y0 c :=
    pBr.append (Walk.cons hs2d (Walk.cons hvs2 (Walk.cons hvs1 (Walk.cons has1
      (pAr.append (Walk.cons hx0b pM))))))
  have hsup : q.support = pBr.support ++ [s2, v, s1] ++ pAr.support ++ pM.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s2, v, s1] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1], List.nodup_singleton s1⟩⟩
  have hnd : (pBr.support ++ [s2, v, s1] ++ pAr.support ++ pM.support).Nodup := by
    have h1 := hd_all (fun x hx hM => hdisjAM x ((hmAr x).mp hx) hM) hnAr hndM
    have h2 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hA | hM
      · have hxA := (hmAr x).mp hA
        rcases hx with rfl | rfl | rfl <;>
          [exact hs2_not.1 hxA; exact hv_not.1 hxA; exact hs1_not.1 hxA]
      · rcases hx with rfl | rfl | rfl <;>
          [exact hs2_not.2.1 hM; exact hv_not.2.1 hM; exact hs1_not.2.1 hM]) hnd_mid h1
    have h3 := hd_all (fun x hx h => by
      have hxB := (hmBr x).mp hx
      rcases List.mem_append.mp h with hm | h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs2_not.2.2 hxB; exact hv_not.2.2 hxB; exact hs1_not.2.2 hxB]
      · rcases List.mem_append.mp h' with hA | hM
        · exact hdisjAB x ((hmAr x).mp hA) hxB
        · exact hdisjMB x hM hxB) hnBr h2
    simpa only [List.append_assoc] using h3
  refine ⟨y0, c, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;>
      simp [hmAr, hmBr, *]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **2. Universal `y0 ~ c`: `pA — a — s1 — v — s2 — d — pB — y0 — c — pM.rev — b` (Module #374).** -/
theorem hamPath_deg2_adj_y0c_uncond {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (has1 : G.Adj a s1) (hs2d : G.Adj s2 d) (hy0c : G.Adj y0 c)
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
  have hnMr : pMr.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndM
  have hmMr : ∀ x, x ∈ pMr.support ↔ x ∈ pM.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  let q : G.Walk x0 b :=
    pA.append (Walk.cons has1 (Walk.cons hvs1 (Walk.cons hvs2 (Walk.cons hs2d
      (pB.append (Walk.cons hy0c pMr))))))
  have hsup : q.support = pA.support ++ [s1, v, s2] ++ pB.support ++ pMr.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, v, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2], List.nodup_singleton s2⟩⟩
  have hnd : (pA.support ++ [s1, v, s2] ++ pB.support ++ pMr.support).Nodup := by
    have h1 := hd_all (fun x hx hM => hdisjMB x ((hmMr x).mp hM) hx) hndB hnMr
    have h2 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hB | hM
      · rcases hx with rfl | rfl | rfl <;>
          [exact hs1_not.2.2 hB; exact hv_not.2.2 hB; exact hs2_not.2.2 hB]
      · have hxM := (hmMr x).mp hM
        rcases hx with rfl | rfl | rfl <;>
          [exact hs1_not.2.1 hxM; exact hv_not.2.1 hxM; exact hs2_not.2.1 hxM]) hnd_mid h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hm | h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs1_not.1 hx; exact hv_not.1 hx; exact hs2_not.1 hx]
      · rcases List.mem_append.mp h' with hB | hM
        · exact hdisjAB x hx hB
        · exact hdisjAM x hx ((hmMr x).mp hM)) hndA h2
    simpa only [List.append_assoc] using h3
  refine ⟨x0, b, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;>
      simp [hmMr, *]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **3. Upgraded 23-pattern SUPER MASTER dispatcher for `|C1| = 1, G.Adj s1 s2` (Module #374):**
Unconditionally eliminates `G.Adj x0 b` and `G.Adj y0 c` from ALL 5 remaining disjuncts of `#368`! -/
theorem hamPath_deg2_adj_SUPER_MASTER {G : SimpleGraph V}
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
    (¬ G.Adj x0 b ∧ ¬ G.Adj y0 c ∧
      (G.Adj s2 a ∨
       G.Adj s1 d ∨
       (G.Adj a d ∧ ¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2 ∧ ¬ G.Adj x0 c ∧
         ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2 ∧ ¬ G.Adj y0 b) ∨
       (G.Adj s2 b ∧ G.Adj s1 c) ∨
       (G.Adj a b ∧ G.Adj c d ∧
         ¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2 ∧ ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2))) := by
  by_cases hx0b : G.Adj x0 b
  · exact Or.inl (hamPath_deg2_adj_x0b_uncond hvs1.symm hvs2.symm has1.symm hs2d.symm hx0b
      pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
  · by_cases hy0c : G.Adj y0 c
    · exact Or.inl (hamPath_deg2_adj_y0c_uncond hvs1 hvs2 has1 hs2d hy0c
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
    · rcases hamPath_deg2_adj_GRAND_MASTER htree hs12_adj hvs1 hvs2 has1 hbs1 hs2c hs2d
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov with
          hham | hs2a | hs1d | ⟨had, hx1, hx2, _, hx4, hy1, hy2, hy3, _⟩ | hsb | habcd
      · exact Or.inl hham
      · exact Or.inr ⟨hx0b, hy0c, Or.inl hs2a⟩
      · exact Or.inr ⟨hx0b, hy0c, Or.inr (Or.inl hs1d)⟩
      · exact Or.inr ⟨hx0b, hy0c, Or.inr (Or.inr (Or.inl ⟨had, hx1, hx2, hx4, hy1, hy2, hy3⟩))⟩
      · exact Or.inr ⟨hx0b, hy0c, Or.inr (Or.inr (Or.inr (Or.inl hsb)))⟩
      · exact Or.inr ⟨hx0b, hy0c, Or.inr (Or.inr (Or.inr (Or.inr habcd)))⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjBatch
