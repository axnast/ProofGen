import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2SharedR3KU2

/-!
# WOWII Conjecture 199 — Two-Arc Adjacent Length-2 Obstructions (Module #185)

Upgrades the edge hypotheses `hw1_a1` (Module #180) and `hw1_b2` (Module #181)
to **arbitrary internally-disjoint `Arc`s** for **ALL `r ≥ 2` and ALL `L ≥ 6`**:

1. **`false_of_adj_len2_u1w2_arc_and_w1a1_disj`**:
   If two consecutive length-2 segments `(a1, u1, w1, b1)` and `(b1, u2, w2, b2)`
   have `B : Arc u1 → w2` and `B2 : Arc w1 → a1` with disjoint interiors,
   the spanning path `b1 — u2 — w2 — B.symm — u1 — w1 — B2 — a1 — C[b2, a1].rev — b2`
   visits all `L` vertices of `cyc` and avoids `H`, contradicting maximality!
2. **`false_of_adj_len2_u1w2_arc_and_w1b2_disj`**:
   If `B : Arc u1 → w2` and `B2 : Arc w1 → b2` with disjoint interiors,
   the spanning path `b1 — u2 — w2 — B.symm — u1 — w1 — B2 — b2 — C[b2, a1] — a1`
   visits all `L` vertices of `cyc` and avoids `H`, contradicting maximality!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2SharedTwoArc

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma arc_mem_support_Cmem_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (B : Arc G cyc H u v) (hz : z ∈ B.p.support) (hzC : Cmem cyc z) :
    z = u ∨ z = v := by
  by_contra h
  push Not at h
  exact (B.interior z hz h.1 h.2).1 hzC

/-- **Two-arc adjacent length-2 `u1 → w2` + `w1 → a1` obstruction (Module #185).** -/
theorem false_of_adj_len2_u1w2_arc_and_w1a1_disj {G : SimpleGraph V} {L : ℕ}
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
    (B2 : Arc G cyc H (cyc (cPred b1)) (cyc a1))
    (hdisj_int : ∀ z ∈ B.p.support, z ∈ B2.p.support → False) :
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
  let mid2 : G.Walk (cyc w1) (cyc b2) := B2.p.append Wtail
  let mid : G.Walk (cyc u1) (cyc b2) := Walk.cons h_u1_w1 mid2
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
  have hB2W_nd : mid2.support.Nodup := by
    rw [Walk.support_append]
    refine List.nodup_append.mpr
      ⟨B2.isPath.support_nodup, (cycSegWalk_isPath hc b2 a1).reverse.support_nodup.tail, ?_⟩
    intro x hx1 y hx2 hxy; subst hxy
    have hmemW : x ∈ Wtail.support := List.mem_of_mem_tail hx2
    have hxC : Cmem cyc x := by
      change x ∈ (cycSegWalk hc b2 a1).reverse.support at hmemW
      rw [Walk.support_reverse, List.mem_reverse] at hmemW
      exact cycSegWalk_mem_Cmem hc b2 a1 hmemW
    obtain ⟨t, rfl⟩ := hxC
    have hw1' : pos a1 (cPred b1) = 2 := pos_w1
    rcases arc_mem_support_Cmem_eq B2 hx1 ⟨t, rfl⟩ with h | h
    · have hp := congrArg (pos a1) (hcyc h)
      exact hnotW t (by omega) (by omega) hmemW
    · have ht : t = a1 := hcyc h
      subst ht
      exact start_not_mem_tail (cycSegWalk_isPath hc b2 t).reverse hx2
  have hmid_nd : mid.support.Nodup := by
    dsimp only [mid]
    rw [Walk.support_cons]
    refine List.nodup_cons.mpr ⟨?_, hB2W_nd⟩
    intro hm
    rw [Walk.support_append] at hm
    rcases List.mem_append.mp hm with hB2 | hW
    · have hw1' : pos a1 (cPred b1) = 2 := pos_w1
      rcases arc_mem_support_Cmem_eq B2 hB2 ⟨u1, rfl⟩ with h | h <;>
        (have hp := congrArg (pos a1) (hcyc h); rw [pos_u1] at hp; (try rw [pos_self] at hp); omega)
    · exact hnotW u1 (by omega) (by omega) (List.mem_of_mem_tail hW)
  have hBm_nd : (B.symm.p.append mid).support.Nodup := by
    rw [Walk.support_append]
    refine List.nodup_append.mpr ⟨B.symm.isPath.support_nodup, hmid_nd.tail, ?_⟩
    intro x hx1 y hx2 hxy; subst hxy
    have hB_mem : x ∈ B.p.support := by
      change x ∈ B.p.reverse.support at hx1
      rwa [Walk.support_reverse, List.mem_reverse] at hx1
    have hmt : mid.support.tail = mid2.support := rfl
    rw [hmt, Walk.support_append] at hx2
    rcases List.mem_append.mp hx2 with hB2 | hW
    · exact hdisj_int x hB_mem hB2
    · have hmemW : x ∈ Wtail.support := List.mem_of_mem_tail hW
      have hxC : Cmem cyc x := by
        change x ∈ (cycSegWalk hc b2 a1).reverse.support at hmemW
        rw [Walk.support_reverse, List.mem_reverse] at hmemW
        exact cycSegWalk_mem_Cmem hc b2 a1 hmemW
      obtain ⟨t, rfl⟩ := hxC
      have hu1' : pos a1 (cSucc a1) = 1 := pos_u1
      have hw2' : pos a1 (cPred b2) = 5 := pos_w2
      rcases (hW_mem t).mp hmemW with ht_eq | ⟨hge, _, _⟩
      · rw [ht_eq] at hB_mem
        rcases arc_mem_support_Cmem_eq B hB_mem ⟨a1, rfl⟩ with h | h <;>
          (have hp := congrArg (pos a1) (hcyc h); rw [pos_self] at hp; omega)
      · rcases arc_mem_support_Cmem_eq B hB_mem ⟨t, rfl⟩ with h | h <;>
          (have hp := congrArg (pos a1) (hcyc h); omega)
  have hP_path : P.IsPath := by
    refine Walk.IsPath.mk' ?_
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
      · have hmt : mid.support.tail = mid2.support := rfl
        rw [hmt, Walk.support_append] at hM
        rcases List.mem_append.mp hM with hB2 | hW
        · have hw1' : pos a1 (cPred b1) = 2 := pos_w1
          rcases arc_mem_support_Cmem_eq B2 hB2 ⟨t, rfl⟩ with h | h <;>
            (have hp := congrArg (pos a1) (hcyc h); (try rw [pos_self] at hp);
             exact ⟨by intro he; rw [he] at hp; omega, by intro he; rw [he] at hp; omega⟩)
        · exact ⟨by intro h; rw [h] at hW; exact hnotW b1 (by omega) (by omega) (List.mem_of_mem_tail hW),
                 by intro h; rw [h] at hW; exact hnotW u2 (by omega) (by omega) (List.mem_of_mem_tail hW)⟩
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
    have hmt : mid.support.tail = mid2.support := rfl
    have hin : cyc i ∈ (B.symm.p.append mid).support ↔
        cyc i ∈ B.symm.p.support ∨ cyc i ∈ B2.p.support ∨ cyc i ∈ Wtail.support := by
      rw [Walk.support_append, hmt, Walk.support_append]
      simp only [List.mem_append]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (List.mem_of_mem_tail h))
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · by_cases ha : cyc i = cyc a1
          · exact Or.inr (Or.inl (by rw [ha]; exact Walk.end_mem_support B2.p))
          · exact Or.inr (Or.inr (by
              have hcons : Wtail.support = cyc a1 :: Wtail.support.tail :=
                (Walk.cons_tail_support Wtail).symm
              rw [hcons] at h
              exact (List.mem_cons.mp h).resolve_left ha))
    have hltL : pos a1 i < L := pos_lt a1 i
    by_cases h0 : pos a1 i = 0
    · have hi : i = a1 := pos_injective a1 (by rw [h0, pos_self])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin.mpr (Or.inr (Or.inl (hi ▸ Walk.end_mem_support B2.p)))))
    by_cases h1 : pos a1 i = 1
    · have hi : i = u1 := pos_injective a1 (by rw [h1, pos_u1])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin.mpr (Or.inl (hi ▸ Walk.end_mem_support B.symm.p))))
    by_cases h2 : pos a1 i = 2
    · have hi : i = w1 := pos_injective a1 (by rw [h2, pos_w1])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin.mpr (Or.inr (Or.inl (hi ▸ Walk.start_mem_support B2.p)))))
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
        · have hmt : mid.support.tail = mid2.support := rfl
          rw [hmt, Walk.support_append] at hM
          rcases List.mem_append.mp hM with hB2 | hW
          · exact arc_support_not_mem_H_of_cycle_endpoints B2 ⟨w1, rfl⟩ ⟨a1, rfl⟩
              hdisj z hB2 hzH
          · have hmemW : z ∈ Wtail.support := List.mem_of_mem_tail hW
            change z ∈ (cycSegWalk hc b2 a1).reverse.support at hmemW
            rw [Walk.support_reverse, List.mem_reverse] at hmemW
            obtain ⟨t, ht⟩ := cycSegWalk_mem_Cmem hc b2 a1 hmemW
            exact hdisj z hzH t ht.symm
  exact false_of_spanning_path hmax hconn hdisj hb1_att hb2_att hb1_ne_b2
    P hP_path hall hnotH

end ProofGen.Conjecture199.BJLemmaVConeL2r2SharedTwoArc
