import ProofGen.Conjecture199.Conjecture199BJCompLemma13Adj2Arc

/-!
# WOWII Conjecture 199 — Zero-`hsingle` Shared-`i0` Forced Structure (Module #180)

Completes the zero-`hsingle` `Arc` upgrade of Modules #165 and #166 for
**ALL `r ≥ 3`**, `L = 2r + 2`, and **arbitrary off-cycle components of
`G - (C ∪ H)`** (NO `hsingle` assumption!):

1. **`false_of_adj_len2_u1w2_arc_and_w1a1`**:
   Zero-`hsingle` `Arc` upgrade of `false_of_adj_len2_u1w2_and_w1a1` (#165):
   if `B : Arc G cyc H (cyc u1) (cyc w2)` and `w1 ~ a1`, maximality of `cyc` is
   contradicted.
2. **`cone_L2r2_shared_i0_forced_multi`**:
   Zero-`hsingle` upgrade of `cone_L2r2_shared_i0_forced` (#166), pairing
   Module #170 (`short_len_2r_add_2_cross_arc_multi`) with Module #179:
   - **`IsEmpty (Arc G cyc H (cyc (cPred i0)) (cyc (cSucc i0)))`**
   - **`Nonempty (Arc G cyc H (cyc (cSucc a1)) (cyc (cPred b2)))`**
   - **`¬ G.Adj (cyc (cSucc i0)) (cyc b2)`**
   - **`¬ G.Adj (cyc (cPred i0)) (cyc a1)`**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMulti

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJCompLemma13RangeMulti
open ProofGen.Conjecture199.BJCompLemma13Adj2Arc
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma arc_mem_support_Cmem_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (B : Arc G cyc H u v) (hz : z ∈ B.p.support) (hzC : Cmem cyc z) :
    z = u ∨ z = v := by
  by_contra h
  push Not at h
  exact (B.interior z hz h.1 h.2).1 hzC

/-- **Zero-`hsingle` arc upgrade of Module #165 (`u1 → w2` + `w1 ~ a1`, Module #180).** -/
theorem false_of_adj_len2_u1w2_arc_and_w1a1 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a1 b1 b2 : Fin L}
    (hb1_att : AttIdx G cyc H b1)
    (hb2_att : AttIdx G cyc H b2)
    (hL6 : 6 ≤ L)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : (L = 6 ∧ b2 = a1) ∨ (6 < L ∧ pos a1 b2 = 6))
    (B : Arc G cyc H (cyc (cSucc a1)) (cyc (cPred b2)))
    (hw1_a1 : G.Adj (cyc (cPred b1)) (cyc a1)) :
    False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hcyc_adj : ∀ i : Fin L, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hc.2.2 i; simpa [cSucc_eq_next] using this
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt
    apply pos_cSucc_of_ne
    intro he
    have hp := congrArg (pos a1) (congrArg cPred he)
    rw [cPred_cSucc] at hp
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  let u1 : Fin L := cSucc a1
  let w1 : Fin L := cPred b1
  let u2 : Fin L := cSucc b1
  let w2 : Fin L := cPred b2
  have pos_u1 : pos a1 u1 = 1 := pos_cSucc_self hL a1
  have pos_w1 : pos a1 w1 = 2 := by
    have hne : a1 ≠ b1 := by intro h; rw [← h, pos_self] at hp_b1; omega
    have := pos_cPred_of_ne (base := a1) (a := b1) hne
    change pos a1 (cPred b1) = 2; omega
  have pos_u2 : pos a1 u2 = 4 := by
    have := hsucc_lt b1 (by omega)
    change pos a1 (cSucc b1) = 4; omega
  have pos_w2 : pos a1 w2 = 5 := by
    rcases hp_b2 with ⟨h6, hba⟩ | ⟨_, hb2⟩
    · change pos a1 (cPred b2) = 5; rw [hba]
      have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1; omega
    · have hne : a1 ≠ b2 := by intro h; rw [← h, pos_self] at hb2; omega
      have := pos_cPred_of_ne (base := a1) (a := b2) hne
      change pos a1 (cPred b2) = 5; omega
  have hb1_ne_b2 : b1 ≠ b2 := by
    intro h
    rcases hp_b2 with ⟨_, hba⟩ | ⟨_, hb2⟩
    · rw [h, hba, pos_self] at hp_b1; omega
    · rw [h, hb2] at hp_b1; omega
  have h_u2_w2 : G.Adj (cyc u2) (cyc w2) := by
    have : cSucc u2 = w2 := by apply pos_injective a1; have h := hsucc_lt u2 (by omega); omega
    exact this ▸ hcyc_adj u2
  have h_u1_w1 : G.Adj (cyc u1) (cyc w1) := by
    have : cSucc u1 = w1 := by apply pos_injective a1; have h := hsucc_lt u1 (by omega); omega
    exact this ▸ hcyc_adj u1
  let Wtail : G.Walk (cyc a1) (cyc b2) := (cycSegWalk hc b2 a1).reverse
  let mid : G.Walk (cyc u1) (cyc b2) := Walk.cons h_u1_w1 (Walk.cons hw1_a1 Wtail)
  let P : G.Walk (cyc b1) (cyc b2) :=
    Walk.cons (hcyc_adj b1) (Walk.cons h_u2_w2 (B.symm.p.append mid))
  have hW_mem : ∀ t : Fin L, cyc t ∈ Wtail.support ↔
      t = a1 ∨ (6 ≤ pos a1 t ∧ pos a1 t < L ∧ b2 ≠ a1) := by
    intro t
    change cyc t ∈ (cycSegWalk hc b2 a1).reverse.support ↔ _
    rw [Walk.support_reverse, List.mem_reverse]
    rcases hp_b2 with ⟨_, hba⟩ | ⟨_, hb2⟩
    · subst hba
      have hnil : cycSegWalk hc b2 b2 = Walk.nil := by
        rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
        exact cycSegWalk_self hc b2
      simp [hnil, hcyc.eq_iff]
    · have hlt : pos a1 a1 < pos a1 b2 := by rw [pos_self]; omega
      have hiff := mem_cycSegWalk_tail_pos_of_gt hc (base := a1) (u := b2) (v := a1) hlt (t := t)
      have hcons : (cycSegWalk hc b2 a1).support = cyc b2 :: (cycSegWalk hc b2 a1).support.tail :=
        (Walk.cons_tail_support _).symm
      rw [hcons, List.mem_cons, hcyc.eq_iff, hiff]
      have hne : b2 ≠ a1 := by intro h; rw [h, pos_self] at hb2; omega
      have htlt : pos a1 t < L := pos_lt a1 t
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨by omega, htlt, hne⟩
        · rcases h with h1 | h2
          · exact Or.inr ⟨by omega, htlt, hne⟩
          · rw [pos_self] at h2; exact Or.inl (pos_injective a1 (by rw [pos_self]; omega))
      · rintro (rfl | ⟨h1, _, _⟩)
        · exact Or.inr (Or.inr (by rw [pos_self]))
        · rcases lt_or_eq_of_le (show pos a1 b2 ≤ pos a1 t by omega) with hlt' | heq
          · exact Or.inr (Or.inl hlt')
          · exact Or.inl (pos_injective a1 heq.symm)
  have hnotW : ∀ x : Fin L, 1 ≤ pos a1 x → pos a1 x ≤ 5 → cyc x ∉ Wtail.support := by
    intro x hx1 hx2 hm
    rcases (hW_mem x).mp hm with rfl | ⟨hge, _, _⟩
    · rw [pos_self] at hx1; omega
    · omega
  have hP_path : P.IsPath := by
    refine Walk.IsPath.mk' ?_
    have hWp : Wtail.IsPath := (cycSegWalk_isPath hc b2 a1).reverse
    have hmid_nd : mid.support.Nodup := by
      dsimp only [mid]
      rw [Walk.support_cons, Walk.support_cons]
      have hne : cyc u1 ≠ cyc w1 := fun h => by
        have := congrArg (pos a1) (hcyc h); omega
      exact List.nodup_cons.mpr ⟨by
        simp only [List.mem_cons, not_or]
        exact ⟨hne, hnotW u1 (by omega) (by omega)⟩,
        List.nodup_cons.mpr ⟨hnotW w1 (by omega) (by omega), hWp.support_nodup⟩⟩
    have hBm_nd : (B.symm.p.append mid).support.Nodup := by
      rw [Walk.support_append]
      refine List.nodup_append.mpr ⟨B.symm.isPath.support_nodup, hmid_nd.tail, ?_⟩
      intro x hx1 y hx2 hxy; subst hxy
      have hmt : mid.support.tail = cyc w1 :: Wtail.support := rfl
      rw [hmt, List.mem_cons] at hx2
      have hu1' : pos a1 (cSucc a1) = 1 := pos_u1
      have hw2' : pos a1 (cPred b2) = 5 := pos_w2
      rcases hx2 with rfl | hW
      · rcases arc_mem_support_Cmem_eq B.symm hx1 ⟨w1, rfl⟩ with h | h <;>
          (have hp := congrArg (pos a1) (hcyc h); rw [pos_w1] at hp; omega)
      · have hxC : Cmem cyc x := by
          change x ∈ (cycSegWalk hc b2 a1).reverse.support at hW
          rw [Walk.support_reverse, List.mem_reverse] at hW
          exact cycSegWalk_mem_Cmem hc b2 a1 hW
        obtain ⟨t, rfl⟩ := hxC
        rcases (hW_mem t).mp hW with ht_eq | ⟨hge, _, _⟩
        · rw [ht_eq] at hx1
          rcases arc_mem_support_Cmem_eq B.symm hx1 ⟨a1, rfl⟩ with h | h <;>
            (have hp := congrArg (pos a1) (hcyc h); rw [pos_self] at hp; omega)
        · rcases arc_mem_support_Cmem_eq B.symm hx1 ⟨t, rfl⟩ with h | h <;>
            (have hp := congrArg (pos a1) (hcyc h); omega)
    have hmem_rest : ∀ t : Fin L, cyc t ∈ (B.symm.p.append mid).support →
        t ≠ b1 ∧ t ≠ u2 := by
      intro t ht
      rw [Walk.support_append] at ht
      rcases List.mem_append.mp ht with hB | hM
      · have hu1' : pos a1 (cSucc a1) = 1 := pos_u1
        have hw2' : pos a1 (cPred b2) = 5 := pos_w2
        rcases arc_mem_support_Cmem_eq B.symm hB ⟨t, rfl⟩ with h | h <;>
          (have hp := congrArg (pos a1) (hcyc h);
           exact ⟨by intro he; rw [he] at hp; omega, by intro he; rw [he] at hp; omega⟩)
      · have hmt : mid.support.tail = cyc w1 :: Wtail.support := rfl
        rw [hmt, List.mem_cons] at hM
        rcases hM with he | hW
        · have hp := congrArg (pos a1) (hcyc he)
          exact ⟨by intro h; rw [h] at hp; omega, by intro h; rw [h] at hp; omega⟩
        · exact ⟨by intro h; rw [h] at hW; exact hnotW b1 (by omega) (by omega) hW,
                 by intro h; rw [h] at hW; exact hnotW u2 (by omega) (by omega) hW⟩
    dsimp only [P]
    rw [Walk.support_cons, Walk.support_cons]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hBm_nd⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with he | hm2
      · have hp := congrArg (pos a1) (hcyc he); change pos a1 b1 = pos a1 u2 at hp; omega
      · exact (hmem_rest b1 hm2).1 rfl
    · intro hm; exact (hmem_rest u2 hm).2 rfl
  have hall : ∀ i : Fin L, cyc i ∈ P.support := by
    intro i
    dsimp only [P]
    rw [Walk.support_cons, Walk.support_cons]
    have hmt : mid.support.tail = cyc w1 :: Wtail.support := rfl
    have hin : cyc i ∈ (B.symm.p.append mid).support ↔
        cyc i ∈ B.symm.p.support ∨ cyc i = cyc w1 ∨ cyc i ∈ Wtail.support := by
      rw [Walk.support_append, hmt]; simp only [List.mem_append, List.mem_cons]
    have hltL : pos a1 i < L := pos_lt a1 i
    by_cases h0 : pos a1 i = 0
    · have hi : i = a1 := pos_injective a1 (by rw [h0, pos_self])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin.mpr (Or.inr (Or.inr ((hW_mem i).mpr (Or.inl hi))))))
    by_cases h1 : pos a1 i = 1
    · have hi : i = u1 := pos_injective a1 (by rw [h1, pos_u1])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin.mpr (Or.inl (hi ▸ Walk.end_mem_support B.symm.p))))
    by_cases h2 : pos a1 i = 2
    · have hi : i = w1 := pos_injective a1 (by rw [h2, pos_w1])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin.mpr (Or.inr (Or.inl (congrArg cyc hi)))))
    by_cases h3 : pos a1 i = 3
    · have hi : i = b1 := pos_injective a1 (by rw [h3, hp_b1])
      rw [hi]; exact List.mem_cons_self
    by_cases h4 : pos a1 i = 4
    · have hi : i = u2 := pos_injective a1 (by rw [h4, pos_u2])
      rw [hi]; exact List.mem_cons_of_mem _ List.mem_cons_self
    by_cases h5 : pos a1 i = 5
    · have hi : i = w2 := pos_injective a1 (by rw [h5, pos_w2])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin.mpr (Or.inl (hi ▸ Walk.start_mem_support B.symm.p))))
    · rcases hp_b2 with ⟨h6, _⟩ | ⟨_, hb2⟩
      · omega
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (hin.mpr (Or.inr (Or.inr
            ((hW_mem i).mpr (Or.inr ⟨by omega, hltL,
              by intro h; rw [h, pos_self] at hb2; omega⟩))))))
  have hnotH : ∀ z ∈ P.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P] at hz
    rw [Walk.support_cons, Walk.support_cons] at hz
    rcases List.mem_cons.mp hz with rfl | hz1
    · exact hdisj _ hzH b1 rfl
    · rcases List.mem_cons.mp hz1 with rfl | hz2
      · exact hdisj _ hzH u2 rfl
      · rw [Walk.support_append] at hz2
        rcases List.mem_append.mp hz2 with hB | hM
        · exact arc_support_not_mem_H_of_cycle_endpoints B.symm ⟨w2, rfl⟩ ⟨u1, rfl⟩
            hdisj z hB hzH
        · have hmt : mid.support.tail = cyc w1 :: Wtail.support := rfl
          rw [hmt, List.mem_cons] at hM
          rcases hM with rfl | hW
          · exact hdisj _ hzH w1 rfl
          · change z ∈ (cycSegWalk hc b2 a1).reverse.support at hW
            rw [Walk.support_reverse, List.mem_reverse] at hW
            obtain ⟨t, ht⟩ := cycSegWalk_mem_Cmem hc b2 a1 hW
            exact hdisj z hzH t ht.symm
  exact false_of_spanning_path hmax hconn hdisj hb1_att hb2_att hb1_ne_b2
    P hP_path hall hnotH

/-- **Zero-`hsingle` all-`r` `Cone G`, `L = 2r + 2` shared-`i0` forced structure (Module #180).** -/
theorem cone_L2r2_shared_i0_forced_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (htough : NotInK G)
    {a1 i0 b2 p : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_att : AttIdx G cyc H p)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hp_lo : 6 ≤ pos a1 p)
    (hp_hi : pos a1 p + 2 ≤ L)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2) :
    IsEmpty (Arc G cyc H (cyc (cPred i0)) (cyc (cSucc i0))) ∧
    Nonempty (Arc G cyc H (cyc (cSucc a1)) (cyc (cPred b2))) ∧
    ¬ G.Adj (cyc (cSucc i0)) (cyc b2) ∧
    ¬ G.Adj (cyc (cPred i0)) (cyc a1) := by
  have hL8 : 8 ≤ L := by omega
  have hL6 : 6 ≤ L := by omega
  have hs_ne_i0 : cSucc p ≠ i0 := by
    intro he
    have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
      intro x hlt
      apply pos_cSucc_of_ne
      intro he2
      have hp := congrArg (pos a1) (congrArg cPred he2)
      rw [cPred_cSucc] at hp
      have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hmax.1.1 a1
      omega
    have hps := hsucc_lt p (by omega)
    rw [he, hp_i0] at hps; omega
  have hi0_s : G.Adj (cyc i0) (cyc (cSucc p)) := huniv (cSucc p) hs_ne_i0
  have hno_w1u2 : IsEmpty (Arc G cyc H (cyc (cPred i0)) (cyc (cSucc i0))) :=
    ⟨fun B => false_of_adj_len2_and_len1_arc hmax hconn hdisj hi0_att hp_att
      hL8 hp_i0 hp_b2 hp_lo hp_hi B hi0_s⟩
  have hcross := short_len_2r_add_2_cross_arc_multi hmax hconn hdisj hHno hHne (by omega)
    hshort hL2r2 htough hu1 hu2 hu_ne hw1 hw2 hw_ne
  have hB12 : Nonempty (Arc G cyc H (cyc (cSucc a1)) (cyc (cPred b2))) := by
    rcases hcross with h1 | ⟨⟨B2⟩⟩
    · exact h1
    · exact (hno_w1u2.false B2.symm).elim
  obtain ⟨B12⟩ := hB12
  have hno_u2b2 : ¬ G.Adj (cyc (cSucc i0)) (cyc b2) :=
    fun h => false_of_adj_len2_u1w2_arc_and_u2b2 hmax hconn hdisj hi0_att ha1_att
      hL6 hp_i0 (Or.inr ⟨by omega, hp_b2⟩) B12 h
  have hno_w1a1 : ¬ G.Adj (cyc (cPred i0)) (cyc a1) :=
    fun h => false_of_adj_len2_u1w2_arc_and_w1a1 hmax hconn hdisj hi0_att hb2_att
      hL6 hp_i0 (Or.inr ⟨by omega, hp_b2⟩) B12 h
  exact ⟨hno_w1u2, ⟨B12⟩, hno_u2b2, hno_w1a1⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMulti
