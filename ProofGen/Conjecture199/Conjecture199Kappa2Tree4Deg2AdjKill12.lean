import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjBatch

/-!
# WOWII Conjecture 199 — A.1: Complete Collapse of Cases 1 (`s2~a`) & 2 (`s1~d`) → 3-Case Master (Module #375)

Cuts `#368` (`hamPath_deg2_adj_GRAND_MASTER`) from **5 residual disjuncts down to JUST 3**
(`a~d`, `s2~b ∧ s1~c`, `a~b ∧ c~d`), unconditionally eliminating `G.Adj s2 a` and `G.Adj s1 d`:

1. **`hamPath_deg2_adj_s2a_cd`**:
     **`pA — a — s2 — v — s1 — b — pM — c — d — pB`**
   closes ALL of `G` unconditionally whenever **`G.Adj s2 a ∧ G.Adj c d`**!
2. **`hamPath_deg2_adj_s1d_ab`**:
     **`pA — a — b — pM — c — s2 — v — s1 — d — pB`**
   closes ALL of `G` unconditionally whenever **`G.Adj s1 d ∧ G.Adj a b`**!
3. **`hamPath_deg2_adj_3CASE_MASTER`**:
   Combines `#350, #354, #359, #363, #365, #367, #368, #372, #374` with (1)–(2) above:
   **EITHER `G` unconditionally has a Hamiltonian path**, **OR** `¬ G.Adj x0 b ∧ ¬ G.Adj y0 c ∧`
   one of just **3** cases:
   - **`G.Adj a d`** (with NO `{x0, y0}–{s1, s2, b, c}` edge),
   - **`G.Adj s2 b ∧ G.Adj s1 c`**,
   - **`G.Adj a b ∧ G.Adj c d`** (with NO `{x0, y0}–{s1, s2, b, c}` edge).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjKill12

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAdMaster
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjEndsClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjBatch

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **1. `s2 ~ a ∧ c ~ d`: `pA — a — s2 — v — s1 — b — pM — c — d — pB` (Module #375).** -/
theorem hamPath_deg2_adj_s2a_cd {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj v s1) (hvs2 : G.Adj s2 v)
    (hs2a : G.Adj a s2) (hs1b : G.Adj s1 b) (hcd : G.Adj c d)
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
    pA.append (Walk.cons hs2a (Walk.cons hvs2 (Walk.cons hvs1 (Walk.cons hs1b
      (pM.append (Walk.cons hcd pB))))))
  have hsup : q.support = pA.support ++ [s2, v, s1] ++ pM.support ++ pB.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s2, v, s1] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1], List.nodup_singleton s1⟩⟩
  have hnd : (pA.support ++ [s2, v, s1] ++ pM.support ++ pB.support).Nodup := by
    have h1 := hd_all hdisjMB hndM hndB
    have h2 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hM | hB
      · rcases hx with rfl | rfl | rfl <;>
          [exact hs2_not.2.1 hM; exact hv_not.2.1 hM; exact hs1_not.2.1 hM]
      · rcases hx with rfl | rfl | rfl <;>
          [exact hs2_not.2.2 hB; exact hv_not.2.2 hB; exact hs1_not.2.2 hB]) hnd_mid h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hm | h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs2_not.1 hx; exact hv_not.1 hx; exact hs1_not.1 hx]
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

/-- **2. `s1 ~ d ∧ a ~ b`: `pA — a — b — pM — c — s2 — v — s1 — d — pB` (Module #375).** -/
theorem hamPath_deg2_adj_s1d_ab {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj v s1) (hvs2 : G.Adj s2 v)
    (hab : G.Adj a b) (hs2c : G.Adj c s2) (hs1d : G.Adj s1 d)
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
    pA.append (Walk.cons hab (pM.append (Walk.cons hs2c
      (Walk.cons hvs2 (Walk.cons hvs1 (Walk.cons hs1d pB))))))
  have hsup : q.support = pA.support ++ pM.support ++ [s2, v, s1] ++ pB.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s2, v, s1] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1], List.nodup_singleton s1⟩⟩
  have hnd : (pA.support ++ pM.support ++ [s2, v, s1] ++ pB.support).Nodup := by
    have h1 := hd_all (fun x hx hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        [exact hs2_not.2.2 hB; exact hv_not.2.2 hB; exact hs1_not.2.2 hB]) hnd_mid hndB
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hm | hB
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs2_not.2.1 hx; exact hv_not.2.1 hx; exact hs1_not.2.1 hx]
      · exact hdisjMB x hx hB) hndM h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hM | h'
      · exact hdisjAM x hx hM
      · rcases List.mem_append.mp h' with hm | hB
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;>
            [exact hs2_not.1 hx; exact hv_not.1 hx; exact hs1_not.1 hx]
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

/-- **3. 3-Case Master Dispatcher (Module #375):**
Eliminates `G.Adj s2 a` and `G.Adj s1 d` completely (via `K_{1,4}` + (1)–(2) + `#359`),
leaving JUST 3 residual cases: `a~d`, `s2~b ∧ s1~c`, and `a~b ∧ c~d`! -/
theorem hamPath_deg2_adj_3CASE_MASTER {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 x0 y0 a b c d : V}
    (hs12_adj : G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (has1 : G.Adj a s1) (hbs1 : G.Adj b s1)
    (hs2c : G.Adj s2 c) (hs2d : G.Adj s2 d)
    (hva : ¬ G.Adj v a) (hvb : ¬ G.Adj v b) (hvc : ¬ G.Adj v c) (hvd : ¬ G.Adj v d)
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
      ((G.Adj a d ∧ ¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2 ∧ ¬ G.Adj x0 c ∧
          ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2 ∧ ¬ G.Adj y0 b) ∨
       (G.Adj s2 b ∧ G.Adj s1 c) ∨
       (G.Adj a b ∧ G.Adj c d ∧
          ¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2 ∧ ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2))) := by
  have hac_ne : a ≠ c := fun h => hdisjAM a pA.end_mem_support (h ▸ pM.end_mem_support)
  have had_ne : a ≠ d := fun h => hdisjAB a pA.end_mem_support (h ▸ pB.start_mem_support)
  have hcd_ne : c ≠ d := fun h => hdisjMB c pM.end_mem_support (h ▸ pB.start_mem_support)
  have hab_ne : a ≠ b := fun h => hdisjAM a pA.end_mem_support (h ▸ pM.start_mem_support)
  have hbd_ne : b ≠ d := fun h => hdisjMB b pM.start_mem_support (h ▸ pB.start_mem_support)
  have hk14 : ∀ {center x1 x2 x3 x4 : V},
      G.Adj center x1 → G.Adj center x2 → G.Adj center x3 → G.Adj center x4 →
      ¬ G.Adj x1 x2 → ¬ G.Adj x1 x3 → ¬ G.Adj x1 x4 →
      ¬ G.Adj x2 x3 → ¬ G.Adj x2 x4 → ¬ G.Adj x3 x4 →
      center ≠ x1 → center ≠ x2 → center ≠ x3 → center ≠ x4 →
      x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → False := by
    intro center x1 x2 x3 x4 h1 h2 h3 h4 h12 h13 h14 h23 h24 h34
      hc1 hc2 hc3 hc4 hn12 hn13 hn14 hn23 hn24 hn34
    let S : Finset V := {x1, x2, x3, x4}
    have hcS : center ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hc1, hc2, hc3, hc4⟩
    have hI : G.IsIndepSet (S : Set V) := by
      intro x hx z hz hxz ha
      simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hx hz
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
      · exact hxz rfl
      · exact h12 ha
      · exact h13 ha
      · exact h14 ha
      · exact h12 ha.symm
      · exact hxz rfl
      · exact h23 ha
      · exact h24 ha
      · exact h13 ha.symm
      · exact h23 ha.symm
      · exact hxz rfl
      · exact h34 ha
      · exact h14 ha.symm
      · exact h24 ha.symm
      · exact h34 ha.symm
      · exact hxz rfl
    have hle := indep_nbrs_le_three_of_tree_le_4 htree hcS hI (fun x hx => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    have hcard : S.card = 4 := by
      change ({x1, x2, x3, x4} : Finset V).card = 4
      rw [Finset.card_insert_of_notMem (by simp [hn12, hn13, hn14]),
          Finset.card_insert_of_notMem (by simp [hn23, hn24]),
          Finset.card_pair hn34]
    omega
  rcases hamPath_deg2_adj_SUPER_MASTER htree hs12_adj hvs1 hvs2 has1 hbs1 hs2c hs2d
    pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov with
      hham | ⟨hx0b, hy0c, hs2a | hs1d | had_c | hsb | habcd⟩
  · exact Or.inl hham
  · -- Case 1: G.Adj s2 a → either c~d (closed by (1)), a~c (closed by #350/#367), or a~d (closed by #359)!
    by_cases hcd : G.Adj c d
    · exact Or.inl (hamPath_deg2_adj_s2a_cd hvs1.symm hvs2.symm hs2a.symm hbs1.symm hcd
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
    · rcases hamPath_deg2_adj_x0d_y0a_dispatch htree hs12_adj hvs1 hvs2 has1 hbs1 hs2c hs2d
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov with
          hham | ⟨hnac, _, _, _, _, _, _, _, _, _⟩
      · exact Or.inl hham
      · by_cases had : G.Adj a d
        · rcases hamPath_deg2_adj_ad_8edge_master hvs1 hvs2.symm has1 hbs1 hs2c hs2d had
            pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov with
              hham | ⟨hx1, hx2, _, hx4, hy1, hy2, hy3, _⟩
          · exact Or.inl hham
          · exact Or.inr ⟨hx0b, hy0c, Or.inl ⟨had, hx1, hx2, hx4, hy1, hy2, hy3⟩⟩
        · exact (hk14 hs2a hs2c hs2d hvs2.symm hnac had (fun h => hva h.symm) hcd
            (fun h => hvc h.symm) (fun h => hvd h.symm)
            (fun h => hs2_not.1 (h ▸ pA.end_mem_support))
            (fun h => hs2_not.2.1 (h ▸ pM.end_mem_support))
            (fun h => hs2_not.2.2 (h ▸ pB.start_mem_support))
            (G.ne_of_adj hvs2.symm)
            hac_ne had_ne (fun h => hv_not.1 (h ▸ pA.end_mem_support))
            hcd_ne (fun h => hv_not.2.1 (h ▸ pM.end_mem_support))
            (fun h => hv_not.2.2 (h ▸ pB.start_mem_support))).elim
  · -- Case 2: G.Adj s1 d → either a~b (closed by (2)), b~d (closed by #350/#367), or a~d (closed by #359)!
    by_cases hab : G.Adj a b
    · exact Or.inl (hamPath_deg2_adj_s1d_ab hvs1.symm hvs2.symm hab hs2c.symm hs1d
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
    · rcases hamPath_deg2_adj_x0d_y0a_dispatch htree hs12_adj hvs1 hvs2 has1 hbs1 hs2c hs2d
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov with
          hham | ⟨_, hnbd, _, _, _, _, _, _, _, _⟩
      · exact Or.inl hham
      · by_cases had : G.Adj a d
        · rcases hamPath_deg2_adj_ad_8edge_master hvs1 hvs2.symm has1 hbs1 hs2c hs2d had
            pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov with
              hham | ⟨hx1, hx2, _, hx4, hy1, hy2, hy3, _⟩
          · exact Or.inl hham
          · exact Or.inr ⟨hx0b, hy0c, Or.inl ⟨had, hx1, hx2, hx4, hy1, hy2, hy3⟩⟩
        · exact (hk14 has1.symm hbs1.symm hs1d hvs1 hab had (fun h => hva h.symm) hnbd
            (fun h => hvb h.symm) (fun h => hvd h.symm)
            (fun h => hs1_not.1 (h ▸ pA.end_mem_support))
            (fun h => hs1_not.2.1 (h ▸ pM.start_mem_support))
            (fun h => hs1_not.2.2 (h ▸ pB.start_mem_support))
            (G.ne_of_adj hvs1)
            hab_ne had_ne (fun h => hv_not.1 (h ▸ pA.end_mem_support))
            hbd_ne (fun h => hv_not.2.1 (h ▸ pM.start_mem_support))
            (fun h => hv_not.2.2 (h ▸ pB.start_mem_support))).elim
  · exact Or.inr ⟨hx0b, hy0c, Or.inl had_c⟩
  · exact Or.inr ⟨hx0b, hy0c, Or.inr (Or.inl hsb)⟩
  · exact Or.inr ⟨hx0b, hy0c, Or.inr (Or.inr habcd)⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjKill12
