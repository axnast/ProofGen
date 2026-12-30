import ProofGen.Conjecture199.Conjecture199BJCompLemma13Multi

/-!
# WOWII Conjecture 199 — Zero-`hsingle` Short-Segment Range and `L = 2r + 2` Cross-Arc (Module #170)

Upgrades Modules #113 and #118 to **arbitrary off-cycle components of
`G - (C ∪ H)`** (zero `hsingle` assumption!) using Module #169
(`BJCompLemma13Multi`):

1. **`short_len_range_2r2_to_3r_multi`**:
   In the short-segment regime (`∀ a b, IsNextAtt a b → fdist a b ≤ 3`) with
   `r = |AttSet| ≥ 2` and `NotInK G`, **`2 * r + 2 ≤ L ∧ L ≤ 3 * r`**.
2. **`short_len_2r_add_2_cross_arc_multi`**:
   When `L = 2 * r + 2` with `B \ C = {u1, u2}` and `C \ B = {w1, w2}`,
   there exists an **arc** (either a direct edge or through an off-cycle
   component of `G - (C ∪ H)`) joining the two distinct length-2 segments:
   **`Nonempty (Arc G cyc H (cyc u1) (cyc w2)) ∨ Nonempty (Arc G cyc H (cyc u2) (cyc w1))`**.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13RangeMulti

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJCompLemma13Multi
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Zero-`hsingle` short-segment length range (Module #170):**
In the short-segment regime with `r = |AttSet| ≥ 2` and `NotInK G` (arbitrary
off-cycle components of `G - (C ∪ H)`), **`2 * r + 2 ≤ L ≤ 3 * r`**. -/
theorem short_len_range_2r2_to_3r_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (htough : NotInK G) :
    2 * (AttSet G cyc H).card + 2 ≤ L ∧ L ≤ 3 * (AttSet G cyc H).card := by
  classical
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  have hBcard : ((AttSet G cyc H).image (@cSucc L)).card = (AttSet G cyc H).card :=
    Finset.card_image_of_injective (AttSet G cyc H) cSucc_injective
  have hIle : (((AttSet G cyc H).image (@cSucc L)) ∩
      ((AttSet G cyc H).image (@cPred L))).card ≤ (AttSet G cyc H).card := by
    have := Finset.card_le_card (Finset.inter_subset_left
      (s₁ := (AttSet G cyc H).image (@cSucc L))
      (s₂ := (AttSet G cyc H).image (@cPred L)))
    omega
  have hge : 2 * (AttSet G cyc H).card ≤ L := by omega
  have hle : L ≤ 3 * (AttSet G cyc H).card := by omega
  have hne0 : L ≠ 2 * (AttSet G cyc H).card := fun heq =>
    all_len1_not_notInK_multi hmax hconn hdisj hHno hHne hr2 heq htough
  have hne1 : L ≠ 2 * (AttSet G cyc H).card + 1 := fun heq =>
    short_len_2r_add_1_not_notInK_multi hmax hconn hdisj hHno hHne hr2 hshort heq htough
  exact ⟨by omega, hle⟩

/-- Helper: given a simple walk in `G - Vatt` starting outside `C ∪ H` and ending
at a vertex of `S2` (where every cycle vertex outside `Vatt` lies in `S1 ∪ S2 ∪ I`
with `I = B ∩ C` disjoint from `S2`), extract its first hit on `C` as a clean path
whose endpoint is in `S1 ∪ S2` and whose earlier vertices avoid `C ∪ H`. -/
private lemma first_hit_S12 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    {S1 S2 : Finset (Fin L)}
    (hS2_notI : ∀ b ∈ S2, b ∉ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L))
    (hcover_rest : ∀ t : Fin L, t ∉ AttSet G cyc H →
      t ∈ S1 ∨ t ∈ S2 ∨
      t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L))
    {u v : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ}}
    (q0 : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk u v)
    (hq0 : q0.IsPath) (huC : ¬ Cmem cyc u.val) (huH : u.val ∉ H)
    (hv : ∃ b ∈ S2, v.val = cyc b) :
    ∃ (c : Fin L) (_ : c ∈ S1 ∨ c ∈ S2)
      (p0 : G.Walk u.val (cyc c)),
      p0.IsPath ∧
      (∀ z ∈ p0.support, z ∈ q0.support.map Subtype.val) ∧
      (∀ z ∈ p0.support, z ≠ cyc c → ¬ Cmem cyc z ∧ z ∉ H) ∧
      (∃ w_end : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ},
        w_end.val = cyc c ∧ w_end ∈ q0.support) := by
  induction q0 with
  | nil =>
    obtain ⟨b, _, heq⟩ := hv
    exact (huC ⟨b, heq.symm⟩).elim
  | cons h1 r1 ih1 =>
    rename_i x1 y1 z1
    have h1G : G.Adj x1.val y1.val := h1
    have hr1 : r1.IsPath := ((Walk.cons_isPath_iff h1 r1).mp hq0).1
    have hu_not : x1 ∉ r1.support := ((Walk.cons_isPath_iff h1 r1).mp hq0).2
    by_cases hy1H : y1.val ∈ H
    · obtain ⟨k, hk⟩ := hHno y1.val hy1H x1.val huH h1G.symm
      exact (huC ⟨k, hk⟩).elim
    · by_cases hy1C : Cmem cyc y1.val
      · obtain ⟨c, hc⟩ := hy1C
        have hc_notA : c ∉ AttSet G cyc H := fun hA =>
          y1.property (by rw [← hc]; exact mem_Vatt.mpr ⟨c, mem_AttSet.mp hA, rfl⟩)
        have hc_or : c ∈ S1 ∨ c ∈ S2 := by
          rcases hcover_rest c hc_notA with h | h | hI
          · exact Or.inl h
          · exact Or.inr h
          · obtain ⟨b, hb2, hvb⟩ := hv
            have hcb := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
              hcard_ne_one hAtt hshort hI r1 hc.symm hvb
            exact absurd (hcb ▸ hI) (hS2_notI b hb2)
        let p0 : G.Walk x1.val (cyc c) := Walk.cons (hc ▸ h1G) Walk.nil
        have hne : x1.val ≠ cyc c := fun he => huC ⟨c, he.symm⟩
        have hy1_mem : y1 ∈ (Walk.cons h1 r1).support := by
          rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support r1)
        refine ⟨c, hc_or, p0,
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hne]), ?_, ?_,
          ⟨y1, hc.symm, hy1_mem⟩⟩
        · intro z hz
          simp only [p0, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rw [Walk.support_cons, List.map_cons]
          rcases hz with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (by
              rw [hc]; exact List.mem_map_of_mem (f := Subtype.val) (Walk.start_mem_support r1))
        · intro z hz hzc
          simp only [p0, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact ⟨huC, huH⟩
          · exact absurd rfl hzc
      · obtain ⟨c, hc_or, p1, hp1, hsub1, hclean1, ⟨wend, hweq, hwmem⟩⟩ :=
          ih1 hr1 hy1C hy1H hv
        have hu_not_p1 : x1.val ∉ p1.support := by
          intro hm
          obtain ⟨z, hz, hzeq⟩ := List.mem_map.mp (hsub1 x1.val hm)
          exact hu_not (Subtype.ext hzeq ▸ hz)
        let p0 : G.Walk x1.val (cyc c) := Walk.cons h1G p1
        have hwmem' : wend ∈ (Walk.cons h1 r1).support := by
          rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hwmem
        refine ⟨c, hc_or, p0, hp1.cons hu_not_p1, ?_, ?_,
          ⟨wend, hweq, hwmem'⟩⟩
        · intro z hz
          simp only [p0, Walk.support_cons, List.mem_cons] at hz
          rw [Walk.support_cons, List.map_cons]
          rcases hz with rfl | hz1
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub1 z hz1)
        · intro z hz hzc
          simp only [p0, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz1
          · exact ⟨huC, huH⟩
          · exact hclean1 z hz1 hzc

/-- **Zero-`hsingle` `L = 2r + 2` cross-arc theorem (Module #170):**
In the short-segment regime with `r = |AttSet| ≥ 2`, `L = 2r + 2`, `NotInK G`,
and arbitrary off-cycle components of `G - (C ∪ H)`:
if `B \ C = {u1, u2}` and `C \ B = {w1, w2}`, then there is an arc between
the two distinct length-2 segments:
`Nonempty (Arc G cyc H (cyc u1) (cyc w2)) ∨ Nonempty (Arc G cyc H (cyc u2) (cyc w1))`. -/
theorem short_len_2r_add_2_cross_arc_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (htough : NotInK G)
    {u1 u2 w1 w2 : Fin L}
    (hu1 : u1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : u2 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : u1 ≠ u2)
    (hw1 : w1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : w2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : w1 ≠ w2) :
    Nonempty (Arc G cyc H (cyc u1) (cyc w2)) ∨
    Nonempty (Arc G cyc H (cyc u2) (cyc w1)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  let B := (AttSet G cyc H).image (@cSucc L)
  let C := (AttSet G cyc H).image (@cPred L)
  let I := B ∩ C
  have hBcard : B.card = (AttSet G cyc H).card :=
    Finset.card_image_of_injective (AttSet G cyc H) cSucc_injective
  have hCcard : C.card = (AttSet G cyc H).card :=
    Finset.card_image_of_injective (AttSet G cyc H) cPred_injective'
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  have hIcard : I.card = (AttSet G cyc H).card - 2 := by
    change L + I.card = 3 * (AttSet G cyc H).card at hid
    omega
  have hBC_sdiff_eq : B \ C = {u1, u2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu1
      · rw [Finset.mem_singleton.mp hx']; exact hu2
    · have hadd : (B \ C).card + I.card = B.card := Finset.card_sdiff_add_card_inter B C
      rw [Finset.card_pair hu_ne]; omega
  have hCB_sdiff_eq : C \ B = {w1, w2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hw1
      · rw [Finset.mem_singleton.mp hx']; exact hw2
    · have hadd : (C \ B).card + I.card = C.card := by
        have := Finset.card_sdiff_add_card_inter C B
        rwa [Finset.inter_comm] at this
      rw [Finset.card_pair hw_ne]; omega
  have hcover := short_cycle_cover_eq hmax (by omega) hAtt hshort
  have hcover_rest : ∀ t : Fin L, t ∉ AttSet G cyc H →
      t ∈ ({u1, w1} : Finset (Fin L)) ∨ t ∈ ({u2, w2} : Finset (Fin L)) ∨ t ∈ I := by
    intro t htA
    have ht : t ∈ AttSet G cyc H ∪ B ∪ C := by rw [hcover]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp ht with htAB | htC
    · rcases Finset.mem_union.mp htAB with hA | htB
      · exact (htA hA).elim
      · by_cases htC : t ∈ C
        · exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨htB, htC⟩))
        · have : t ∈ ({u1, u2} : Finset (Fin L)) :=
            hBC_sdiff_eq ▸ Finset.mem_sdiff.mpr ⟨htB, htC⟩
          rcases Finset.mem_insert.mp this with rfl | h2
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr (Or.inl (by rw [Finset.mem_singleton.mp h2]; exact Finset.mem_insert_self _ _))
    · by_cases htB : t ∈ B
      · exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨htB, htC⟩))
      · have : t ∈ ({w1, w2} : Finset (Fin L)) :=
          hCB_sdiff_eq ▸ Finset.mem_sdiff.mpr ⟨htC, htB⟩
        rcases Finset.mem_insert.mp this with rfl | h2
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Or.inr (Or.inl (by
            rw [Finset.mem_singleton.mp h2]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  -- Existence of a walk in `G - Vatt` between `{u1, w1}` and `{u2, w2}` by `NotInK G`
  obtain ⟨h0, hh0⟩ := hHne
  let Vset : Finset V := Vatt G cyc H
  have hVcard : Vset.card = (AttSet G cyc H).card := card_Vatt_eq_AttSet hcyc
  have hnotV_B : ∀ k ∈ B, cyc k ∉ Vset := by
    intro k hk hm
    obtain ⟨j, hj, hEq⟩ := mem_Vatt.mp hm
    have hjk : j = k := hcyc hEq
    subst hjk
    obtain ⟨i, hi, hiEq⟩ := Finset.mem_image.mp hk
    exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hi) (hiEq ▸ hj)
  have hnotV_C : ∀ k ∈ C, cyc k ∉ Vset := by
    intro k hk hm
    obtain ⟨j, hj, hEq⟩ := mem_Vatt.mp hm
    have hjk : j = k := hcyc hEq
    subst hjk
    obtain ⟨i, hi, hiEq⟩ := Finset.mem_image.mp hk
    exact false_of_att_consec hmax hconn hdisj (hiEq ▸ hj)
      (by rw [cSucc_cPred]; exact mem_AttSet.mp hi)
  have hreach_12 : ∃ (w : (G.induce ((Vset : Set V)ᶜ)).Walk
      ⟨cyc u1, hnotV_B u1 (Finset.mem_sdiff.mp hu1).1⟩
      ⟨cyc u2, hnotV_B u2 (Finset.mem_sdiff.mp hu2).1⟩), True := by
    by_contra hno
    let S : Finset V := insert h0 (insert (cyc u1) (insert (cyc u2) (I.image cyc)))
    have hS_notV : ∀ x ∈ S, x ∉ Vset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact not_mem_Vatt_of_mem_H hdisj hh0
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact hnotV_B u1 (Finset.mem_sdiff.mp hu1).1
        · rcases Finset.mem_insert.mp hx2 with rfl | hx3
          · exact hnotV_B u2 (Finset.mem_sdiff.mp hu2).1
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx3
            exact hnotV_B s (Finset.mem_inter.mp hs).1
    have hScard : S.card = (AttSet G cyc H).card + 1 := by
      have hu1_notI : cyc u1 ∉ I.image cyc := fun hm => by
        obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp hm
        exact (Finset.mem_sdiff.mp hu1).2 (hcyc hEq ▸ (Finset.mem_inter.mp hs).2)
      have hu2_notI : cyc u2 ∉ I.image cyc := fun hm => by
        obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp hm
        exact (Finset.mem_sdiff.mp hu2).2 (hcyc hEq ▸ (Finset.mem_inter.mp hs).2)
      have hh0_not : h0 ∉ insert (cyc u1) (insert (cyc u2) (I.image cyc)) := by
        simp only [Finset.mem_insert]
        rintro (he | he | hm)
        · exact hdisj h0 hh0 u1 he
        · exact hdisj h0 hh0 u2 he
        · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
          exact hdisj h0 hh0 s hs.symm
      rw [Finset.card_insert_of_notMem hh0_not,
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert]
            rintro (he | hm)
            · exact hu_ne (hcyc he)
            · exact hu1_notI hm),
          Finset.card_insert_of_notMem hu2_notI,
          Finset.card_image_of_injective _ hcyc, hIcard]
      omega
    let f : {x : V // x ∈ S} → (G.induce ((Vset : Set V)ᶜ)).ConnectedComponent :=
      fun ⟨x, hx⟩ => (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk ⟨x, hS_notV x hx⟩
    have hf_inj : Function.Injective f := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      apply Subtype.ext
      change (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ =
        (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ at hxy
      rw [SimpleGraph.ConnectedComponent.eq] at hxy
      obtain ⟨w⟩ := hxy
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · have hyH := walk_from_H_stays_in_H hmax hconn hdisj hHno (by omega) hAtt hshort w hh0
        rcases Finset.mem_insert.mp hy with rfl | hy1
        · rfl
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact absurd hyH (fun h => hdisj _ h u1 rfl)
          · rcases Finset.mem_insert.mp hy2 with rfl | hy3
            · exact absurd hyH (fun h => hdisj _ h u2 rfl)
            · obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hy3
              exact absurd (heq ▸ hyH) (fun h => hdisj _ h s rfl)
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact absurd (walk_from_H_stays_in_H hmax hconn hdisj hHno (by omega)
              hAtt hshort w.reverse hh0) (fun h => hdisj _ h u1 rfl)
          · rcases Finset.mem_insert.mp hy1 with rfl | hy2
            · rfl
            · rcases Finset.mem_insert.mp hy2 with rfl | hy3
              · exact (hno ⟨w, trivial⟩).elim
              · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy3
                have := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
                  (by omega) hAtt hshort hs w.reverse rfl rfl
                exact absurd (this ▸ (Finset.mem_inter.mp hs).2) (Finset.mem_sdiff.mp hu1).2
        · rcases Finset.mem_insert.mp hx2 with rfl | hx3
          · rcases Finset.mem_insert.mp hy with rfl | hy1
            · exact absurd (walk_from_H_stays_in_H hmax hconn hdisj hHno (by omega)
                hAtt hshort w.reverse hh0) (fun h => hdisj _ h u2 rfl)
            · rcases Finset.mem_insert.mp hy1 with rfl | hy2
              · exact (hno ⟨w.reverse, trivial⟩).elim
              · rcases Finset.mem_insert.mp hy2 with rfl | hy3
                · rfl
                · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy3
                  have := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
                    (by omega) hAtt hshort hs w.reverse rfl rfl
                  exact absurd (this ▸ (Finset.mem_inter.mp hs).2) (Finset.mem_sdiff.mp hu2).2
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx3
            rcases Finset.mem_insert.mp hy with rfl | hy1
            · exact absurd (walk_from_H_stays_in_H hmax hconn hdisj hHno (by omega)
                hAtt hshort w.reverse hh0) (fun h => hdisj _ h s rfl)
            · rcases Finset.mem_insert.mp hy1 with rfl | hy2
              · have := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
                  (by omega) hAtt hshort hs w rfl rfl
                exact absurd (this ▸ (Finset.mem_inter.mp hs).2) (Finset.mem_sdiff.mp hu1).2
              · rcases Finset.mem_insert.mp hy2 with rfl | hy3
                · have := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
                    (by omega) hAtt hshort hs w rfl rfl
                  exact absurd (this ▸ (Finset.mem_inter.mp hs).2) (Finset.mem_sdiff.mp hu2).2
                · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy3
                  exact congrArg cyc (no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
                    (by omega) hAtt hshort hs w rfl rfl)
    have hcard_cc : (AttSet G cyc H).card + 1 ≤
        Nat.card (G.induce ((Vset : Set V)ᶜ)).ConnectedComponent := by
      have h1 := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_coe, ← Nat.card_eq_fintype_card] at h1
      omega
    have hVne : Vset.Nonempty := by
      obtain ⟨a, ha⟩ := hAtt
      exact ⟨cyc a, mem_Vatt.mpr ⟨a, mem_AttSet.mp ha, rfl⟩⟩
    have hle := htough Vset hVne
    omega
  obtain ⟨w, _⟩ := hreach_12
  -- Extract the crossing arc from `{u1, w1}` to `{u2, w2}` along `w.toPath`
  have hS1_disj_S2 : Disjoint ({u1, w1} : Finset (Fin L)) ({u2, w2} : Finset (Fin L)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · exact hu_ne rfl
    · exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_sdiff.mp hw2).1
    · exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_sdiff.mp hu2).1
    · exact hw_ne rfl
  have hS2_notI : ∀ b ∈ ({u2, w2} : Finset (Fin L)), b ∉ I := by
    intro b hb hI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_inter.mp hI).2
    · exact (Finset.mem_sdiff.mp hw2).2 (Finset.mem_inter.mp hI).1
  have hS1_noH : ∀ s ∈ ({u1, w1} : Finset (Fin L)), ∀ h ∈ H, ¬ G.Adj (cyc s) h := by
    intro s hs h hh hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hu1).1
      exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hi) ⟨h, hh, hEq ▸ hadj⟩
    · obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hw1).1
      exact false_of_att_consec hmax hconn hdisj ⟨h, hh, hEq ▸ hadj⟩
        (by rw [cSucc_cPred]; exact mem_AttSet.mp hi)
  have hfind_arc : ∀ n : ℕ, ∀ {a b : {x : V // x ∈ (Vset : Set V)ᶜ}},
      ∀ (p : (G.induce ((Vset : Set V)ᶜ)).Walk a b),
      p.length ≤ n → p.IsPath →
      (∃ s ∈ ({u1, w1} : Finset (Fin L)), a.val = cyc s) →
      (∃ t ∈ ({u2, w2} : Finset (Fin L)), b.val = cyc t) →
      ∃ s ∈ ({u1, w1} : Finset (Fin L)), ∃ t ∈ ({u2, w2} : Finset (Fin L)),
        Nonempty (Arc G cyc H (cyc s) (cyc t)) := by
    intro n
    induction n with
    | zero =>
      intro a b p hlen _ ⟨s, hs, h1⟩ ⟨t, ht, h2⟩
      have h0 : p.length = 0 := by omega
      have hab : a = b := Walk.eq_of_length_eq_zero h0
      have hst : s = t := hcyc (h1.symm.trans (by rw [hab]; exact h2))
      subst hst
      exact (Finset.disjoint_left.mp hS1_disj_S2 hs ht).elim
    | succ k ih =>
      intro a b p hlen hp ⟨s, hs, h1⟩ ⟨t, ht, h2⟩
      cases p with
      | nil =>
        have hst : s = t := hcyc (h1.symm.trans h2)
        subst hst
        exact (Finset.disjoint_left.mp hS1_disj_S2 hs ht).elim
      | cons hadj rest =>
        rename_i y
        have hadjG : G.Adj a.val y.val := hadj
        have hrest_len : rest.length ≤ k := by simp at hlen; omega
        have hrest_p : rest.IsPath := ((Walk.cons_isPath_iff hadj rest).mp hp).1
        by_cases hyH : y.val ∈ H
        · exact (hS1_noH s hs y.val hyH (h1 ▸ hadjG)).elim
        · by_cases hyC : Cmem cyc y.val
          · obtain ⟨c, hc⟩ := hyC
            have hc_notA : c ∉ AttSet G cyc H := fun hA =>
              y.property (by rw [← hc]; exact mem_Vatt.mpr ⟨c, mem_AttSet.mp hA, rfl⟩)
            rcases hcover_rest c hc_notA with hc1 | hc2 | hcI
            · exact ih rest hrest_len hrest_p ⟨c, hc1, hc.symm⟩ ⟨t, ht, h2⟩
            · exact ⟨s, hs, c, hc2, ⟨Arc.of_adj (by rw [← h1, hc]; exact hadjG)⟩⟩
            · have hct := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
                (by omega) hAtt hshort hcI rest hc.symm h2
              exact (hS2_notI t ht (hct ▸ hcI)).elim
          · obtain ⟨c, hc_or, p0, _, _, hclean, ⟨wend, hweq, hwmem⟩⟩ :=
              first_hit_S12 hmax hconn hdisj hHno (by omega) hAtt hshort
                hS2_notI hcover_rest rest hrest_p hyC hyH ⟨t, ht, h2⟩
            rcases hc_or with hc1 | hc2
            · have hdrop_le : (rest.dropUntil wend hwmem).length ≤ k :=
                le_trans (Walk.length_dropUntil_le_length rest hwmem) hrest_len
              have hdrop_p : (rest.dropUntil wend hwmem).IsPath :=
                hrest_p.dropUntil hwmem
              exact ih (rest.dropUntil wend hwmem) hdrop_le hdrop_p
                ⟨c, hc1, hweq⟩ ⟨t, ht, h2⟩
            · refine ⟨s, hs, c, hc2, ⟨Arc.ofWalk (Walk.cons (h1 ▸ hadjG) p0) ?_⟩⟩
              intro z hz hzs hzc
              rw [Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz1
              · exact absurd rfl hzs
              · exact hclean z hz1 hzc
  obtain ⟨s, hs, t, ht, ⟨Barc⟩⟩ :=
    hfind_arc w.toPath.val.length w.toPath.val le_rfl w.toPath.property
      ⟨u1, Finset.mem_insert_self _ _, rfl⟩
      ⟨u2, Finset.mem_insert_self _ _, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · obtain ⟨i, hi, hsi⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hu1).1
    obtain ⟨j, hj, htj⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hu2).1
    exact (no_arc_USucc_distinct hmax hconn hdisj
      (fun h => hu_ne (by rw [← hsi, ← htj, h]))
      (mem_AttSet.mp hi) (mem_AttSet.mp hj) (by rw [hsi, htj]; exact Barc)).elim
  · exact Or.inl ⟨Barc⟩
  · exact Or.inr ⟨Barc.symm⟩
  · obtain ⟨i, hi, hsi⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hw1).1
    obtain ⟨j, hj, htj⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hw2).1
    exact (no_arc_WPred_distinct hmax hconn hdisj
      (fun h => hw_ne (by rw [← hsi, ← htj, h]))
      (mem_AttSet.mp hi) (mem_AttSet.mp hj) (by rw [hsi, htj]; exact Barc)).elim

end ProofGen.Conjecture199.BJCompLemma13RangeMulti
