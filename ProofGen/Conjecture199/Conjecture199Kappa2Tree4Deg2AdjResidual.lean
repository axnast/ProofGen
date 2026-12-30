import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjDoubleStar
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjAbCdClose

/-!
# WOWII Conjecture 199 — A.1: Closing `a~b ∧ s1~c` and `s2~b ∧ c~d` With Zero Extra Chords (Module #365)

Directly kills **2 of the 4 exact cases** forced by **#345** (`deg2_adj_ds_combined`)
on `p = pA — a — s1 — b — pM — c — s2 — d — pB` (`N(v) = {s1, s2}`, `G.Adj s1 s2`):

1. **`hamPath_deg2_adj_ab_s1c`** (**ZERO extra chords!**):
     **`pA — a — b — pM — c — s1 — v — s2 — d — pB`**
   closes ALL of `G` unconditionally whenever **`G.Adj a b ∧ G.Adj s1 c`**!
2. **`hamPath_deg2_adj_s2b_cd`** (**ZERO extra chords!**):
     **`pA — a — s1 — v — s2 — b — pM — c — d — pB`**
   closes ALL of `G` unconditionally whenever **`G.Adj s2 b ∧ G.Adj c d`**!
3. **`hamPath_deg2_adj_ds_4way_dispatch`**:
   Combines **#345**, **#363**, and (1)–(2) above:
   whenever `¬ G.Adj a c ∧ ¬ G.Adj b d ∧ ¬ G.Adj s2 a ∧ ¬ G.Adj s1 d ∧ ¬ G.Adj a d`,
   **EITHER `G` unconditionally has a Hamiltonian path**, **OR**:
   - **`G.Adj s2 b ∧ G.Adj s1 c`**, OR
   - **`G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2 ∧ ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjResidual

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjDoubleStar
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAbCdClose

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **1. `a ~ b ∧ s1 ~ c`: `pA — a — b — pM — c — s1 — v — s2 — d — pB` (Module #365).**
ZERO extra `{x0, y0}` chords needed! -/
theorem hamPath_deg2_adj_ab_s1c {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2) (hs2d : G.Adj s2 d)
    (hab : G.Adj a b) (hcs1 : G.Adj c s1)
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
  let q : G.Walk x0 y0 :=
    pA.append (Walk.cons hab (pM.append (Walk.cons hcs1
      (Walk.cons hvs1 (Walk.cons hvs2 (Walk.cons hs2d pB))))))
  have hsup : q.support = pA.support ++ pM.support ++ [s1, v, s2] ++ pB.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, v, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2], List.nodup_singleton s2⟩⟩
  have hnd : (pA.support ++ pM.support ++ [s1, v, s2] ++ pB.support).Nodup := by
    have h1 := hd_all (fun x hx hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        [exact hs1_not.2.2 hB; exact hv_not.2.2 hB; exact hs2_not.2.2 hB]) hnd_mid hndB
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hm | hB
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs1_not.2.1 hx; exact hv_not.2.1 hx; exact hs2_not.2.1 hx]
      · exact hdisjMB x hx hB) hndM h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hM | h'
      · exact hdisjAM x hx hM
      · rcases List.mem_append.mp h' with hm | hB
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;>
            [exact hs1_not.1 hx; exact hv_not.1 hx; exact hs2_not.1 hx]
        · exact hdisjAB x hx hB) hndA h2
    simpa only [List.append_assoc] using h3
  refine ⟨x0, y0, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **2. `s2 ~ b ∧ c ~ d`: `pA — a — s1 — v — s2 — b — pM — c — d — pB` (Module #365).**
ZERO extra `{x0, y0}` chords needed! -/
theorem hamPath_deg2_adj_s2b_cd {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2) (has1 : G.Adj a s1)
    (hs2b : G.Adj s2 b) (hcd : G.Adj c d)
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
  let q : G.Walk x0 y0 :=
    pA.append (Walk.cons has1 (Walk.cons hvs1 (Walk.cons hvs2
      (Walk.cons hs2b (pM.append (Walk.cons hcd pB))))))
  have hsup : q.support = pA.support ++ [s1, v, s2] ++ pM.support ++ pB.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, v, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2], List.nodup_singleton s2⟩⟩
  have hnd : (pA.support ++ [s1, v, s2] ++ pM.support ++ pB.support).Nodup := by
    have h1 := hd_all hdisjMB hndM hndB
    have h2 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hM | hB
      · rcases hx with rfl | rfl | rfl <;>
          [exact hs1_not.2.1 hM; exact hv_not.2.1 hM; exact hs2_not.2.1 hM]
      · rcases hx with rfl | rfl | rfl <;>
          [exact hs1_not.2.2 hB; exact hv_not.2.2 hB; exact hs2_not.2.2 hB]) hnd_mid h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hm | h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs1_not.1 hx; exact hv_not.1 hx; exact hs2_not.1 hx]
      · rcases List.mem_append.mp h' with hM | hB
        · exact hdisjAM x hx hM
        · exact hdisjAB x hx hB) hndA h2
    simpa only [List.append_assoc] using h3
  refine ⟨x0, y0, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **3. Complete 4-way double-star dispatcher (Module #365):**
Combines `#345` + `#363` + (1)–(2) above! -/
theorem hamPath_deg2_adj_ds_4way_dispatch {G : SimpleGraph V}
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
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support)
    (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d)
    (hns2a : ¬ G.Adj s2 a) (hns1d : ¬ G.Adj s1 d) (hnad : ¬ G.Adj a d) :
    (∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian) ∨
    (G.Adj s2 b ∧ G.Adj s1 c) ∨
    (G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2 ∧ ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2) := by
  have hab : a ≠ b := fun h => hdisjAM a pA.end_mem_support (h ▸ pM.start_mem_support)
  have hac : a ≠ c := fun h => hdisjAM a pA.end_mem_support (h ▸ pM.end_mem_support)
  have had : a ≠ d := fun h => hdisjAB a pA.end_mem_support (h ▸ pB.start_mem_support)
  have hbd : b ≠ d := fun h => hdisjMB b pM.start_mem_support (h ▸ pB.start_mem_support)
  have hcd : c ≠ d := fun h => hdisjMB c pM.end_mem_support (h ▸ pB.start_mem_support)
  obtain ⟨h1, h2⟩ := deg2_adj_ds_combined htree hs12_adj has1.symm hbs1.symm hs2c hs2d
    ⟨fun h => hs1_not.1 (h ▸ pA.end_mem_support),
     fun h => hs2_not.1 (h ▸ pA.end_mem_support)⟩
    ⟨fun h => hs1_not.2.1 (h ▸ pM.start_mem_support),
     fun h => hs2_not.2.1 (h ▸ pM.start_mem_support)⟩
    ⟨fun h => hs1_not.2.1 (h ▸ pM.end_mem_support),
     fun h => hs2_not.2.1 (h ▸ pM.end_mem_support)⟩
    ⟨fun h => hs1_not.2.2 (h ▸ pB.start_mem_support),
     fun h => hs2_not.2.2 (h ▸ pB.start_mem_support)⟩
    hab hac had hbd hcd hnac hnbd hns2a hns1d hnad
  rcases h1 with hs2b | hab_e <;> rcases h2 with hs1c | hcd_e
  · exact Or.inr (Or.inl ⟨hs2b, hs1c⟩)
  · exact Or.inl (hamPath_deg2_adj_s2b_cd hvs1 hvs2 has1 hs2b hcd_e
      pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
  · exact Or.inl (hamPath_deg2_adj_ab_s1c hvs1 hvs2 hs2d hab_e hs1c.symm
      pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
  · rcases hamPath_deg2_adj_ab_cd_4edge_master hvs1 hvs2.symm hab_e hcd_e
      pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov with
        hham | ⟨hx1, hx2, hy1, hy2⟩
    · exact Or.inl hham
    · exact Or.inr (Or.inr ⟨hab_e, hcd_e, hx1, hx2, hy1, hy2⟩)

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjResidual
