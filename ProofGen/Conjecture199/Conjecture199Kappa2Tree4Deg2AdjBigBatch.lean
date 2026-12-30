import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjCase4TwoConn

/-!
# WOWII Conjecture 199 — A.1: Big Batch — Exact Segment-Length & Order Bounds Across All 3 Residual Cases (Module #385)

Proves in one unified batch for all **3 remaining residual cases** of `#375`
(`hamPath_deg2_adj_3CASE_MASTER`):

1. **`deg2_case4_pB_has_internal`** & **`deg2_case4_pB_length_ge_two`**:
   Symmetric mirror of `#384`: in Case 4 (`s2~b ∧ s1~c`, `¬ a~d`), `2`-connectivity forces
   `2 ≤ pB.length` (so `3 ≤ pB.support.length`).
2. **`deg2_case3_pA_length_ge_two`** & **`deg2_case3_pB_length_ge_two`**:
   In Case 3 (`G.Adj a d`), since `x0` has NO neighbor in `{v, s1, s2, d, y0} ∪ pM.support`
   (`#354, #359, #367, #374, #377`), `δ(G) ≥ 2` forces **`2 ≤ pA.length`** and **`2 ≤ pB.length`**!
3. **`deg2_case3_card_ge_eleven`** & **`deg2_case4_card_ge_eleven`**:
   In BOTH Case 3 (`a~d`) and Case 4 (`s2~b ∧ s1~c`, `¬ a~d`), when `b ≠ c`:
   `3 (pA) + 2 (pM) + 3 (pB) + 3 ({v, s1, s2}) =` **`11 ≤ Fintype.card V`**!
4. **`deg2_case5_pA_pos`** & **`deg2_case5_pB_pos`**:
   In Case 5 (`a~b ∧ c~d`), `¬ x0~s1 ∧ ¬ y0~s2` immediately forces **`1 ≤ pA.length ∧ 1 ≤ pB.length`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjBigBatch

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase4TwoConn

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma walk_length_add_one_eq_card {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hnd : p.support.Nodup) :
    p.support.toFinset.card = p.length + 1 := by
  rw [List.toFinset_card_of_nodup hnd, Walk.length_support]

private lemma card_from_partition {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2) (hv1 : v ≠ s1) (hv2 : v ≠ s2)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB.support) :
    pA.length + pM.length + pB.length + 6 ≤ Fintype.card V := by
  let S : List V := [v, s1, s2] ++ pA.support ++ pM.support ++ pB.support
  have hnd_mid : ([v, s1, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [hv1, hv2],
      List.nodup_cons.mpr ⟨by simp [hs12], List.nodup_singleton s2⟩⟩
  have hnd_app : ∀ {X Y : List V}, (∀ x ∈ X, x ∉ Y) → X.Nodup → Y.Nodup → (X ++ Y).Nodup :=
    fun h hX hY => List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩
  have hndS : S.Nodup := by
    have h1 := hnd_app hdisjMB hndM hndB
    have h2 := hnd_app (fun x hx h => by
      rcases List.mem_append.mp h with hM | hB
      · exact hdisjAM x hx hM
      · exact hdisjAB x hx hB) hndA h1
    have h3 := hnd_app (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hA | h'
      · rcases hx with rfl | rfl | rfl <;>
          [exact hv_not.1 hA; exact hs1_not.1 hA; exact hs2_not.1 hA]
      · rcases List.mem_append.mp h' with hM | hB
        · rcases hx with rfl | rfl | rfl <;>
            [exact hv_not.2.1 hM; exact hs1_not.2.1 hM; exact hs2_not.2.1 hM]
        · rcases hx with rfl | rfl | rfl <;>
            [exact hv_not.2.2 hB; exact hs1_not.2.2 hB; exact hs2_not.2.2 hB]) hnd_mid h2
    simpa only [S, List.append_assoc] using h3
  have hcard : S.toFinset.card = pA.length + pM.length + pB.length + 6 := by
    rw [List.toFinset_card_of_nodup hndS]
    simp only [S, List.length_append, List.length_cons, List.length_nil, Walk.length_support]
    omega
  have hle : S.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- **1. Symmetric mirror of `#384`: Case 4 forces an internal vertex in `pB` (Module #385).** -/
theorem deg2_case4_pB_has_internal {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndB : pB.support.Nodup)
    (hno_cut : (G.induce ({s2} : Set V)ᶜ).Connected)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hs1_not_B : s1 ∉ pB.support)
    (hs1_ne_s2 : s1 ≠ s2)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hv_not_B : v ∉ pB.support)
    (hvd : ¬ G.Adj d v) (hvy0 : ¬ G.Adj y0 v)
    (hy0_esc : ∀ w, (w = s1 ∨ w ∈ pM.support ∨ w ∈ pA.support) → ¬ G.Adj y0 w)
    (hd_esc : ∀ w, (w = s1 ∨ w ∈ pM.support ∨ w ∈ pA.support) → ¬ G.Adj d w)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    ∃ u ∈ pB.support, u ≠ d ∧ u ≠ y0 := by
  have hmBr : ∀ x, x ∈ pB.reverse.support ↔ x ∈ pB.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  have hndBr : pB.reverse.support.Nodup := by
    rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndB
  obtain ⟨u, hu, h1, h2⟩ := deg2_case4_pA_has_internal pB.reverse pM pA.reverse hndBr hno_cut
    ⟨fun h => hs2_not.2.2 ((hmBr s2).mp h), hs2_not.2.1,
     fun h => hs2_not.1 (by rw [Walk.support_reverse, List.mem_reverse] at h; exact h)⟩
    (fun h => hs1_not_B ((hmBr s1).mp h))
    hs1_ne_s2
    (fun x hx => hdisjMB x |> fun _ => fun hM => hdisjMB x hM ((hmBr x).mp hx))
    (fun x hx hA => hdisjAB x (by rw [Walk.support_reverse, List.mem_reverse] at hA; exact hA)
      ((hmBr x).mp hx))
    (fun h => hv_not_B ((hmBr v).mp h))
    hvd hvy0
    (fun w hw => hy0_esc w (by
      rcases hw with rfl | hM | hA
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hM)
      · exact Or.inr (Or.inr (by rw [Walk.support_reverse, List.mem_reverse] at hA; exact hA))))
    (fun w hw => hd_esc w (by
      rcases hw with rfl | hM | hA
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hM)
      · exact Or.inr (Or.inr (by rw [Walk.support_reverse, List.mem_reverse] at hA; exact hA))))
    (fun x => by
      rcases hcov x with h | h | h | hA | hM | hB
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [Walk.support_reverse, List.mem_reverse]; exact hA)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hM))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((hmBr x).mpr hB)))))
  exact ⟨u, (hmBr u).mp hu, h2, h1⟩

/-- **2. Case 4 forces `2 ≤ pB.length` (Module #385).** -/
theorem deg2_case4_pB_length_ge_two {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndB : pB.support.Nodup)
    (hno_cut : (G.induce ({s2} : Set V)ᶜ).Connected)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hs1_not_B : s1 ∉ pB.support)
    (hs1_ne_s2 : s1 ≠ s2)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hv_not_B : v ∉ pB.support)
    (hvd : ¬ G.Adj d v) (hvy0 : ¬ G.Adj y0 v)
    (hy0_esc : ∀ w, (w = s1 ∨ w ∈ pM.support ∨ w ∈ pA.support) → ¬ G.Adj y0 w)
    (hd_esc : ∀ w, (w = s1 ∨ w ∈ pM.support ∨ w ∈ pA.support) → ¬ G.Adj d w)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    2 ≤ pB.length := by
  obtain ⟨u, huB, hud, huy0⟩ := deg2_case4_pB_has_internal pA pM pB hndB hno_cut
    hs2_not hs1_not_B hs1_ne_s2 hdisjAB hdisjMB hv_not_B hvd hvy0 hy0_esc hd_esc hcov
  cases pB with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at huB
    exact (hud huB).elim
  | @cons _ w _ _ rest =>
    cases rest with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at huB
      exact (huB.elim hud huy0).elim
    | cons _ _ => simp

/-- **3. Case 3 (`a~d`): if `x0` has no neighbor outside `pA`, `deg(x0) ≥ 2` forces `2 ≤ pA.length`
(Module #385).** -/
theorem deg2_case3_pA_length_ge_two {G : SimpleGraph V}
    {x0 a : V} (pA : G.Walk x0 a)
    (hdeg2 : ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj x0 w1 ∧ G.Adj x0 w2)
    (hconf : ∀ w : V, G.Adj x0 w → w ∈ pA.support) :
    2 ≤ pA.length := by
  obtain ⟨w1, w2, hne, h1, h2⟩ := hdeg2
  have hm1 : w1 ∈ pA.support := hconf w1 h1
  have hm2 : w2 ∈ pA.support := hconf w2 h2
  have hx1 : x0 ≠ w1 := G.ne_of_adj h1
  have hx2 : x0 ≠ w2 := G.ne_of_adj h2
  cases pA with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hm1
    exact (hx1 hm1.symm).elim
  | @cons _ u _ _ rest =>
    cases rest with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
      rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2'
      · exact (hx1 h1'.symm).elim
      · exact (hx1 h1'.symm).elim
      · exact (hx2 h2'.symm).elim
      · exact (hne (h1'.trans h2'.symm)).elim
    | cons _ _ => simp

/-- **4. Symmetric Case 3: `2 ≤ pB.length` (Module #385).** -/
theorem deg2_case3_pB_length_ge_two {G : SimpleGraph V}
    {d y0 : V} (pB : G.Walk d y0)
    (hdeg2 : ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj y0 w1 ∧ G.Adj y0 w2)
    (hconf : ∀ w : V, G.Adj y0 w → w ∈ pB.support) :
    2 ≤ pB.length := by
  have h := deg2_case3_pA_length_ge_two pB.reverse hdeg2
    (fun w hw => by rw [Walk.support_reverse, List.mem_reverse]; exact hconf w hw)
  rw [Walk.length_reverse] at h
  exact h

/-- **5. Case 3/4 order bound: `11 ≤ Fintype.card V` whenever `2 ≤ pA.length`, `1 ≤ pM.length`,
and `2 ≤ pB.length` (Module #385).** -/
theorem deg2_adj_card_ge_eleven {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2) (hv1 : v ≠ s1) (hv2 : v ≠ s2)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB.support)
    (hlA : 2 ≤ pA.length) (hlM : 1 ≤ pM.length) (hlB : 2 ≤ pB.length) :
    11 ≤ Fintype.card V := by
  have h := card_from_partition pA pM pB hndA hndM hndB hs12 hv1 hv2
    hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not
  omega

/-- **6. Case 5 (`a~b ∧ c~d`): `¬ x0~s1 ∧ ¬ y0~s2` forces `1 ≤ pA.length ∧ 1 ≤ pB.length`
(Module #385).** -/
theorem deg2_case5_pA_pB_pos {G : SimpleGraph V}
    {s1 s2 x0 y0 a d : V}
    (has1 : G.Adj a s1) (hs2d : G.Adj s2 d)
    (hx0s1 : ¬ G.Adj x0 s1) (hy0s2 : ¬ G.Adj y0 s2)
    (pA : G.Walk x0 a) (pB : G.Walk d y0) :
    1 ≤ pA.length ∧ 1 ≤ pB.length := by
  constructor
  · cases pA with
    | nil => exact (hx0s1 has1).elim
    | cons _ _ => simp
  · cases pB with
    | nil => exact (hy0s2 hs2d.symm).elim
    | cons _ _ => simp

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjBigBatch

