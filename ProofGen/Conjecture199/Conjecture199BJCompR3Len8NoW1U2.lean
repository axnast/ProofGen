import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2SharedR3Final
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2SharedMultiClose

/-!
# WOWII Conjecture 199 — General Zero-`hsingle` `r = 3`, `L = 8`: `Arc w1 u2` Is Forced! (Module #188)

Eliminates **`huniv`** completely from the `r = 3, L = 8` closure (Modules #186–#187),
handling **ALL placements of `i0`** (both Case A and Case B) with **arbitrary
off-cycle components of `G - (C ∪ H)`** (ZERO `hsingle` assumption!):

**Theorem `r3_len8_forces_w1u2_arc_multi`:**
In ANY connected graph with `κ(G) = 3`, `|AttSet| = 3`, `L = 8`, `AlphaLe G 4`,
`hshort`, `hHno`, two adjacent length-2 segments `(a1, u1, w1, b1)` and
`(b1, u2, w2, b2)`, and length-1 segment `(b2, s, a1)` (`s ∈ B ∩ C`):
- If `IsEmpty (Arc w1 u2)` and `Nonempty (Arc u1 w2)`:
  1. `¬ G.Adj w1 a1` (by #180 `false_of_adj_len2_u1w2_arc_and_w1a1`) and
     `¬ G.Adj w1 b2` (by #181 `false_of_adj_len2_u1w2_arc_and_w1b2`).
  2. Every neighbor of `w1` lies in `{u1, b1}` or in `G - (C ∪ H)`.
  3. From `κ(G) = 3`, `w1` has an off-cycle neighbor `y1 ∈ G - (C ∪ H)`.
  4. The 5-element set `{h0, cyc s, y1, cyc u1, cyc u2}` against `AlphaLe G 4`
     forces `G.Adj y1 (cyc u1)`.
  5. `false_of_insert_adj_cSucc` (#186) gives **`False`**!
- Combined with `short_len_2r_add_2_cross_arc_multi` (#170), this **unconditionally
  forces `Nonempty (Arc (cyc (cPred b1)) (cyc (cSucc b1)))`** in ALL `r = 3, L = 8`
  graphs!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompR3Len8NoW1U2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompLemma13Multi
open ProofGen.Conjecture199.BJCompLemma13RangeMulti
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMulti
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMultiClose
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Close
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Final
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General zero-`hsingle` `r = 3, L = 8`: `IsEmpty (Arc w1 u2) ∧ Nonempty (Arc u1 w2)`
is impossible, for ANY placement of `i0` (Module #188).** -/
theorem r3_len8_false_of_no_w1u2_and_u1w2_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    {a1 b1 b2 : Fin L}
    (ha1_att : AttIdx G cyc H a1)
    (hb1_att : AttIdx G cyc H b1)
    (hb2_att : AttIdx G cyc H b2)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hno_w1u2 : IsEmpty (Arc G cyc H (cyc (cPred b1)) (cyc (cSucc b1))))
    (hB12 : Nonempty (Arc G cyc H (cyc (cSucc a1)) (cyc (cPred b2)))) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hAtt3 : AttSet G cyc H = {a1, b1, b2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_AttSet.mpr ha1_att
      · exact mem_AttSet.mpr hb1_att
      · exact mem_AttSet.mpr hb2_att
    · have h12 : a1 ≠ b1 := fun h => by rw [h, pos_self] at hp_b1; omega
      have h13 : a1 ≠ b2 := fun h => by rw [h, pos_self] at hp_b2; omega
      have h23 : b1 ≠ b2 := fun h => by rw [h, hp_b2] at hp_b1; omega
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [h23]
      · simp [h12, h13]
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt
    apply pos_cSucc_of_ne
    intro he
    have hp0 := congrArg (pos a1) (congrArg cPred he)
    rw [cPred_cSucc] at hp0
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  let u1 : Fin L := cSucc a1
  let w1 : Fin L := cPred b1
  let u2 : Fin L := cSucc b1
  let w2 : Fin L := cPred b2
  let s : Fin L := cSucc b2
  have hpos_u1 : pos a1 u1 = 1 := pos_cSucc_self hL a1
  have hpos_w1 : pos a1 w1 = 2 := by
    have hne : a1 ≠ b1 := fun h => by rw [← h, pos_self] at hp_b1; omega
    have := pos_cPred_of_ne (base := a1) (a := b1) hne
    change pos a1 (cPred b1) = 2; omega
  have hpos_u2 : pos a1 u2 = 4 := by
    have := hsucc_lt b1 (by omega)
    change pos a1 (cSucc b1) = 4; omega
  have hpos_w2 : pos a1 w2 = 5 := by
    have hne : a1 ≠ b2 := fun h => by rw [← h, pos_self] at hp_b2; omega
    have := pos_cPred_of_ne (base := a1) (a := b2) hne
    change pos a1 (cPred b2) = 5; omega
  have hpos_s : pos a1 s = 7 := by
    have := hsucc_lt b2 (by omega)
    change pos a1 (cSucc b2) = 7; omega
  have hnot_att : ∀ t : Fin L, pos a1 t = 1 ∨ pos a1 t = 2 ∨ pos a1 t = 4 ∨
      pos a1 t = 5 ∨ pos a1 t = 7 → t ∉ AttSet G cyc H := by
    intro t ht hm
    rw [hAtt3] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> (try rw [pos_self] at ht) <;> omega
  have hnotV : ∀ t : Fin L, pos a1 t = 1 ∨ pos a1 t = 2 ∨ pos a1 t = 4 ∨
      pos a1 t = 5 ∨ pos a1 t = 7 → cyc t ∉ Vatt G cyc H := by
    intro t ht hv
    obtain ⟨k, hk, hEq⟩ := mem_Vatt.mp hv
    exact hnot_att t ht (hcyc hEq ▸ mem_AttSet.mpr hk)
  have hcs_eq : s = cPred a1 := by
    apply pos_injective a1
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  have hs_in_I : s ∈ (AttSet G cyc H).image (@cSucc L) ∩
      (AttSet G cyc H).image (@cPred L) :=
    Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hb2_att),
       hcs_eq ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr ha1_att)⟩
  obtain ⟨B12⟩ := hB12
  have hno_w1a1 : ¬ G.Adj (cyc w1) (cyc a1) := fun h =>
    false_of_adj_len2_u1w2_arc_and_w1a1 hmax hconn hdisj hb1_att hb2_att
      (by omega) hp_b1 (Or.inr ⟨by omega, hp_b2⟩) B12 h
  have hno_w1b2 : ¬ G.Adj (cyc w1) (cyc b2) := fun h =>
    false_of_adj_len2_u1w2_arc_and_w1b2 hmax hconn hdisj hb1_att ha1_att
      (by omega) hp_b1 (Or.inr ⟨by omega, hp_b2⟩) B12 h
  have hno_w1_w2 : ¬ G.Adj (cyc w1) (cyc w2) := fun h =>
    no_arc_WPred_distinct hmax hconn hdisj
      (fun he => by rw [he, hp_b2] at hp_b1; omega) hb1_att hb2_att (Arc.of_adj h)
  have hno_w1_s : ¬ G.Adj (cyc w1) (cyc s) := by
    intro hadj
    let vs : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
      ⟨cyc s, hnotV s (by omega)⟩
    let vw : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
      ⟨cyc w1, hnotV w1 (by omega)⟩
    let w : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk vs vw :=
      Walk.cons (show (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Adj vs vw from hadj.symm)
        Walk.nil
    have hEq := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
      (by omega) hAtt hshort hs_in_I w rfl rfl
    have hp := congrArg (pos a1) hEq
    omega
  -- Every neighbor of `w1` lies in `{u1, b1}` or in `G - (C ∪ H)`
  have hw1_nbrs : ∀ y : V, G.Adj (cyc w1) y →
      y = cyc u1 ∨ y = cyc b1 ∨ (¬ Cmem cyc y ∧ y ∉ H) := by
    intro y hadj
    by_cases hyH : y ∈ H
    · exact (hnot_att w1 (by omega) (mem_AttSet.mpr ⟨y, hyH, hadj⟩)).elim
    · by_cases hyC : Cmem cyc y
      · obtain ⟨t, rfl⟩ := hyC
        have hlt8 : pos a1 t < 8 := by have := pos_lt a1 t; omega
        have hcases : pos a1 t = 0 ∨ pos a1 t = 1 ∨ pos a1 t = 2 ∨ pos a1 t = 3 ∨
            pos a1 t = 4 ∨ pos a1 t = 5 ∨ pos a1 t = 6 ∨ pos a1 t = 7 := by omega
        rcases hcases with h | h | h | h | h | h | h | h
        · have ht : t = a1 := pos_injective a1 (h.trans (pos_self a1).symm)
          exact absurd (ht ▸ hadj) hno_w1a1
        · exact Or.inl (congrArg cyc (pos_injective a1 (by rw [h, hpos_u1])))
        · exact absurd (congrArg cyc (pos_injective a1 (by rw [h, hpos_w1]))) (G.ne_of_adj hadj).symm
        · exact Or.inr (Or.inl (congrArg cyc (pos_injective a1 (by rw [h, hp_b1]))))
        · have ht : t = u2 := pos_injective a1 (h.trans hpos_u2.symm)
          exact (hno_w1u2.false (Arc.of_adj (by rwa [ht] at hadj))).elim
        · have ht : t = w2 := pos_injective a1 (h.trans hpos_w2.symm)
          exact absurd (ht ▸ hadj) hno_w1_w2
        · have ht : t = b2 := pos_injective a1 (h.trans hp_b2.symm)
          exact absurd (ht ▸ hadj) hno_w1b2
        · have ht : t = s := pos_injective a1 (h.trans hpos_s.symm)
          exact absurd (ht ▸ hadj) hno_w1_s
      · exact Or.inr (Or.inr ⟨hyC, hyH⟩)
  -- Get an off-cycle neighbor `y1` of `w1` from `κ(G) = 3`
  obtain ⟨h0, hh0⟩ := hHne
  have hcard4 : 4 ≤ Fintype.card V := by
    have hle : L ≤ Fintype.card V := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cyc hcyc
    omega
  have hw1_ne_b1 : cyc w1 ≠ cyc b1 := fun h => by
    have hp := congrArg (pos a1) (hcyc h); omega
  obtain ⟨z1, z2, hzne, hz1b, hz2b, ha1z, ha2z⟩ :=
    exists_two_nbrs_ne_of_kappa_ge_three hG hκ hcard4 hw1_ne_b1
      ⟨h0, hdisj h0 hh0 w1, hdisj h0 hh0 b1⟩
  have ⟨y1, hy1C, hy1H, hw1_y1⟩ :
      ∃ y1 : V, ¬ Cmem cyc y1 ∧ y1 ∉ H ∧ G.Adj (cyc w1) y1 := by
    rcases hw1_nbrs z1 ha1z with h1 | h1 | h1
    · rcases hw1_nbrs z2 ha2z with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hzne
      · exact absurd h2 hz2b
      · exact ⟨z2, h2.1, h2.2, ha2z⟩
    · exact absurd h1 hz1b
    · exact ⟨z1, h1.1, h1.2, ha1z⟩
  -- Force `G.Adj y1 (cyc u1)` from `{h0, cyc s, y1, cyc u1, cyc u2}` against `AlphaLe G 4`
  have hno_h0_cyc : ∀ t : Fin L, t ∉ AttSet G cyc H → ¬ G.Adj h0 (cyc t) :=
    fun t ht h => ht (mem_AttSet.mpr ⟨h0, hh0, h.symm⟩)
  have hno_h0_y1 : ¬ G.Adj h0 y1 := fun h => by
    obtain ⟨k, hk⟩ := hHno h0 hh0 y1 hy1H h; exact hy1C ⟨k, hk⟩
  have hno_s_other : ∀ t : Fin L, t ≠ s →
      (pos a1 t = 1 ∨ pos a1 t = 4) → ¬ G.Adj (cyc s) (cyc t) := by
    intro t hne ht hadj
    let vs : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
      ⟨cyc s, hnotV s (by omega)⟩
    let vt : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
      ⟨cyc t, hnotV t (by rcases ht with h | h <;> omega)⟩
    let w : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk vs vt :=
      Walk.cons (show (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Adj vs vt from hadj)
        Walk.nil
    have hEq := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
      (by omega) hAtt hshort hs_in_I w rfl rfl
    exact hne hEq.symm
  have hno_s_y1 : ¬ G.Adj (cyc s) y1 := by
    intro hadj
    have hy1V : y1 ∉ Vatt G cyc H := fun hv => by
      obtain ⟨k, _, hEq⟩ := mem_Vatt.mp hv; exact hy1C ⟨k, hEq⟩
    let vs : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
      ⟨cyc s, hnotV s (by omega)⟩
    let vy : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} := ⟨y1, hy1V⟩
    let vw : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
      ⟨cyc w1, hnotV w1 (by omega)⟩
    let w : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk vs vw :=
      Walk.cons (show (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Adj vs vy from hadj)
        (Walk.cons (show (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Adj vy vw from hw1_y1.symm)
          Walk.nil)
    have hEq := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
      (by omega) hAtt hshort hs_in_I w rfl rfl
    have hp := congrArg (pos a1) hEq
    omega
  have hno_y1_u2 : ¬ G.Adj y1 (cyc u2) := by
    intro hadj
    have hne_w1u2 : cyc w1 ≠ cyc u2 := fun h => by
      have hp := congrArg (pos a1) (hcyc h); omega
    let B : Arc G cyc H (cyc w1) (cyc u2) :=
      { p := Walk.cons hw1_y1 (Walk.cons hadj Walk.nil)
        isPath := Walk.IsPath.cons
          (Walk.IsPath.cons Walk.IsPath.nil
            (by simp [show y1 ≠ cyc u2 from fun h => hy1C ⟨u2, h.symm⟩]))
          (by simp [show cyc w1 ≠ y1 from fun h => hy1C ⟨w1, h⟩, hne_w1u2])
        interior := fun z hz hzw hzu => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact absurd rfl hzw
          · exact ⟨hy1C, hy1H⟩
          · exact absurd rfl hzu }
    exact hno_w1u2.false B
  have hno_u1_u2 : ¬ G.Adj (cyc u1) (cyc u2) := fun h =>
    no_arc_USucc_distinct hmax hconn hdisj
      (fun he => by rw [he, pos_self] at hp_b1; omega) ha1_att hb1_att (Arc.of_adj h)
  have hy1_u1 : G.Adj y1 (cyc u1) := by
    by_contra hnot
    let I : Finset V := {h0, cyc s, y1, cyc u1, cyc u2}
    have hcard : I.card = 5 := by
      have hne_cyc : ∀ x y : Fin L, pos a1 x ≠ pos a1 y → cyc x ≠ cyc y :=
        fun _ _ hxy he => hxy (congrArg (pos a1) (hcyc he))
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_cyc u1 u2 (by omega)]
      · simp [show y1 ≠ cyc u1 from fun h => hy1C ⟨u1, h.symm⟩,
              show y1 ≠ cyc u2 from fun h => hy1C ⟨u2, h.symm⟩]
      · simp [show cyc s ≠ y1 from fun h => hy1C ⟨s, h⟩,
              hne_cyc s u1 (by omega), hne_cyc s u2 (by omega)]
      · simp [hdisj h0 hh0 s, show h0 ≠ y1 from fun h => hy1H (h ▸ hh0),
              hdisj h0 hh0 u1, hdisj h0 hh0 u2]
    have hInd : G.IsIndepSet (I : Set V) := by
      intro x hx z hz hxz hadj
      simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hz
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl | rfl
      all_goals try exact hxz rfl
      all_goals try exact hno_h0_cyc _ (hnot_att _ (by omega)) hadj
      all_goals try exact hno_h0_cyc _ (hnot_att _ (by omega)) hadj.symm
      all_goals try exact hno_h0_y1 hadj
      all_goals try exact hno_h0_y1 hadj.symm
      all_goals try exact hno_s_y1 hadj
      all_goals try exact hno_s_y1 hadj.symm
      all_goals try exact hno_s_other _ (fun h => by have := congrArg (pos a1) h; omega) (by omega) hadj
      all_goals try exact hno_s_other _ (fun h => by have := congrArg (pos a1) h; omega) (by omega) hadj.symm
      all_goals try exact hno_y1_u2 hadj
      all_goals try exact hno_y1_u2 hadj.symm
      all_goals try exact hno_u1_u2 hadj
      all_goals try exact hno_u1_u2 hadj.symm
      all_goals try exact hnot hadj
      all_goals try exact hnot hadj.symm
    have hle := halpha I hInd
    omega
  have hcu1 : cSucc u1 = w1 := by
    apply pos_injective a1
    have := hsucc_lt u1 (by omega); omega
  exact false_of_insert_adj_cSucc hmax hy1C hy1_u1.symm (hcu1 ▸ hw1_y1.symm)

/-- **Unconditional zero-`hsingle` `r = 3, L = 8` forcing theorem (Module #188):**
In ANY `r = 3, L = 8` configuration (independent of `huniv`!), an arc
`w1 → u2` between the two adjacent length-2 segments MUST exist! -/
theorem r3_len8_forces_w1u2_arc_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 b1 b2 : Fin L}
    (ha1_att : AttIdx G cyc H a1)
    (hb1_att : AttIdx G cyc H b1)
    (hb2_att : AttIdx G cyc H b2)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc b1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc b1)
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred b1 ≠ cPred b2) :
    Nonempty (Arc G cyc H (cyc (cPred b1)) (cyc (cSucc b1))) := by
  by_contra hnone
  have hno : IsEmpty (Arc G cyc H (cyc (cPred b1)) (cyc (cSucc b1))) :=
    ⟨fun B => hnone ⟨B⟩⟩
  have hcross := short_len_2r_add_2_cross_arc_multi hmax hconn hdisj hHno hHne
    (by omega) hshort (by omega) htough hu1 hu2 hu_ne hw1 hw2 hw_ne
  rcases hcross with h12 | ⟨⟨B21⟩⟩
  · exact r3_len8_false_of_no_w1u2_and_u1w2_arc hmax hconn hdisj hHno hG hκ
      hHne hr halpha hshort hL8 ha1_att hb1_att hb2_att hp_b1 hp_b2 hno h12
  · exact hno.false B21.symm

end ProofGen.Conjecture199.BJCompR3Len8NoW1U2
