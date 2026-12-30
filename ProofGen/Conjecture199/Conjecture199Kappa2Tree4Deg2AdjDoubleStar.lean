import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjFullMaster

/-!
# WOWII Conjecture 199 — A.1: Double-Star Kills & New Reroutes for `|C1| = 1, G.Adj s1 s2` (Module #345)

On the Hamiltonian path `p = pA — a — s1 — b — pM — c — s2 — d — pB` of `G - {v}`
(where `N(v) = {s1, s2}`, `s1 ≠ s2`, `G.Adj s1 s2`, `¬ G.Adj a c`, `¬ G.Adj b d`),
`TreeLe G 4` gives **two exact nuclear double-star kills** on edge `s1 ~ s2`:

1. **`deg2_adj_ds_abd`**:
   `A1 = {a, b}, A2 = {d}` on edge `s1 ~ s2` yields **`|A1| + |A2| = 3 > 2`**, forcing:
     **`G.Adj s2 a ∨ G.Adj s2 b ∨ G.Adj s1 d ∨ G.Adj a b ∨ G.Adj a d`**!
2. **`deg2_adj_ds_acd`**:
   Symmetric `A1 = {a}, A2 = {c, d}` on edge `s1 ~ s2` forces:
     **`G.Adj s2 a ∨ G.Adj s1 c ∨ G.Adj s1 d ∨ G.Adj c d ∨ G.Adj a d`**!
3. **`deg2_adj_ds_combined`**:
   If `¬ G.Adj s2 a ∧ ¬ G.Adj s1 d ∧ ¬ G.Adj a d`, then
     **`(G.Adj s2 b ∨ G.Adj a b) ∧ (G.Adj s1 c ∨ G.Adj c d)`**!
4. **`hamPath_of_deg2_adj_reroute_ab_cy0`**:
   Explicit unconditional Hamiltonian path when **`G.Adj a b ∧ G.Adj c y0`**:
     **`pA — a — b — pM — c — y0 — pB.rev — d — s2 — v — s1`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjDoubleStar

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Double-star kill on `s1 ~ s2` with `A1 = {a, b}, A2 = {d}` (Module #345).** -/
theorem deg2_adj_ds_abd {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 a b d : V}
    (hs12 : G.Adj s1 s2)
    (hs1a : G.Adj s1 a) (hs1b : G.Adj s1 b) (hs2d : G.Adj s2 d)
    (ha_ne : a ≠ s1 ∧ a ≠ s2) (hb_ne : b ≠ s1 ∧ b ≠ s2) (hd_ne : d ≠ s1 ∧ d ≠ s2)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hnbd : ¬ G.Adj b d) :
    G.Adj s2 a ∨ G.Adj s2 b ∨ G.Adj s1 d ∨ G.Adj a b ∨ G.Adj a d := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hns2a, hns2b, hns1d, hnab, hnad⟩ := hnone
  let A1 : Finset V := {a, b}
  let A2 : Finset V := {d}
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [A1, A2, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    subst hx2
    rcases hx1 with h | h <;> [exact had h.symm; exact hbd h.symm]
  have hs1_not : s1 ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨ha_ne.1.symm, hb_ne.1.symm⟩, hd_ne.1.symm⟩
  have hs2_not : s2 ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨ha_ne.2.symm, hb_ne.2.symm⟩, hd_ne.2.symm⟩
  have hI : G.IsIndepSet ((A1 ∪ A2 : Finset V) : Set V) := by
    intro x hx z hz hxz h
    simp only [Finset.mem_coe, A1, A2, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx hz
    rcases hx with (rfl | rfl) | rfl <;> rcases hz with (rfl | rfl) | rfl
    · exact hxz rfl
    · exact hnab h
    · exact hnad h
    · exact hnab h.symm
    · exact hxz rfl
    · exact hnbd h
    · exact hnad h.symm
    · exact hnbd h.symm
    · exact hxz rfl
  have hle := double_star_priv_le_two_of_tree_le_4 htree hs12 hdisj hs1_not hs2_not hI
    (fun x hx => by
      simp only [A1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hs1a; exact hs1b])
    (fun x hx => by
      simp only [A1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hns2a; exact hns2b])
    (fun x hx => by simp only [A2, Finset.mem_singleton] at hx; subst hx; exact hs2d)
    (fun x hx => by simp only [A2, Finset.mem_singleton] at hx; subst hx; exact hns1d)
  have hc1 : A1.card = 2 := Finset.card_pair hab
  have hc2 : A2.card = 1 := Finset.card_singleton d
  omega

/-- **Symmetric double-star kill on `s1 ~ s2` with `A1 = {a}, A2 = {c, d}` (Module #345).** -/
theorem deg2_adj_ds_acd {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 a c d : V}
    (hs12 : G.Adj s1 s2)
    (hs1a : G.Adj s1 a) (hs2c : G.Adj s2 c) (hs2d : G.Adj s2 d)
    (ha_ne : a ≠ s1 ∧ a ≠ s2) (hc_ne : c ≠ s1 ∧ c ≠ s2) (hd_ne : d ≠ s1 ∧ d ≠ s2)
    (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hnac : ¬ G.Adj a c) :
    G.Adj s2 a ∨ G.Adj s1 c ∨ G.Adj s1 d ∨ G.Adj c d ∨ G.Adj a d := by
  rcases deg2_adj_ds_abd htree hs12.symm hs2d hs2c hs1a
    ⟨hd_ne.2, hd_ne.1⟩ ⟨hc_ne.2, hc_ne.1⟩ ⟨ha_ne.2, ha_ne.1⟩
    hcd.symm had.symm hac.symm (fun h => hnac h.symm) with h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.symm)))

/-- **Combined double-star kill on `s1 ~ s2` (Module #345):**
If `¬ s2~a ∧ ¬ s1~d ∧ ¬ a~d`, then `(s2~b ∨ a~b) ∧ (s1~c ∨ c~d)`! -/
theorem deg2_adj_ds_combined {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 a b c d : V}
    (hs12 : G.Adj s1 s2)
    (hs1a : G.Adj s1 a) (hs1b : G.Adj s1 b) (hs2c : G.Adj s2 c) (hs2d : G.Adj s2 d)
    (ha_ne : a ≠ s1 ∧ a ≠ s2) (hb_ne : b ≠ s1 ∧ b ≠ s2)
    (hc_ne : c ≠ s1 ∧ c ≠ s2) (hd_ne : d ≠ s1 ∧ d ≠ s2)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d)
    (hns2a : ¬ G.Adj s2 a) (hns1d : ¬ G.Adj s1 d) (hnad : ¬ G.Adj a d) :
    (G.Adj s2 b ∨ G.Adj a b) ∧ (G.Adj s1 c ∨ G.Adj c d) := by
  refine ⟨?_, ?_⟩
  · rcases deg2_adj_ds_abd htree hs12 hs1a hs1b hs2d ha_ne hb_ne hd_ne hab had hbd hnbd with
      h | h | h | h | h
    · exact absurd h hns2a
    · exact Or.inl h
    · exact absurd h hns1d
    · exact Or.inr h
    · exact absurd h hnad
  · rcases deg2_adj_ds_acd htree hs12 hs1a hs2c hs2d ha_ne hc_ne hd_ne hcd hac had hnac with
      h | h | h | h | h
    · exact absurd h hns2a
    · exact Or.inl h
    · exact absurd h hns1d
    · exact Or.inr h
    · exact absurd h hnad

/-- **Explicit rerouting `pA — a — b — pM — c — y0 — pB.rev — d — s2 — v — s1` (Module #345):**
Closes ALL of `G` unconditionally whenever **`G.Adj a b ∧ G.Adj c y0`** holds! -/
theorem hamPath_of_deg2_adj_reroute_ab_cy0 {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj v s1) (hvs2 : G.Adj s2 v)
    (hds2 : G.Adj d s2) (hab : G.Adj a b) (hcy0 : G.Adj c y0)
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
  let pBr : G.Walk y0 d := pB.reverse
  have hnBr : pBr.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndB
  have hmBr : ∀ x, x ∈ pBr.support ↔ x ∈ pB.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  let q : G.Walk x0 s1 :=
    pA.append (Walk.cons hab (pM.append (Walk.cons hcy0
      (pBr.append (Walk.cons hds2 (Walk.cons hvs2 (Walk.cons hvs1 Walk.nil)))))))
  have hsup : q.support = pA.support ++ pM.support ++ pBr.support ++ [s2, v, s1] := by
    simp only [q, Walk.support_append, Walk.support_cons, Walk.support_nil,
      List.tail_cons, List.append_assoc]
  have hnd_tail : ([s2, v, s1] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1], List.nodup_singleton s1⟩⟩
  have hnd_all : (pA.support ++ pM.support ++ pBr.support ++ [s2, v, s1]).Nodup := by
    have h1 := hd_all (fun x hx ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hs2_not.2.2 ((hmBr _).mp hx)
      · exact hv_not.2.2 ((hmBr _).mp hx)
      · exact hs1_not.2.2 ((hmBr _).mp hx)) hnBr hnd_tail
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hB | ht
      · exact hdisjMB x hx ((hmBr x).mp hB)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact hs2_not.2.1 hx
        · exact hv_not.2.1 hx
        · exact hs1_not.2.1 hx) hndM h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hM | h'
      · exact hdisjAM x hx hM
      · rcases List.mem_append.mp h' with hB | ht
        · exact hdisjAB x hx ((hmBr x).mp hB)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact hs2_not.1 hx
          · exact hv_not.1 hx
          · exact hs1_not.1 hx) hndA h2
    simpa only [List.append_assoc] using h3
  refine ⟨x0, s1, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB
    · simp
    · simp
    · simp
    · simp [hA]
    · simp [hM]
    · simp [(hmBr x).mpr hB]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjDoubleStar