import ProofGen.Conjecture199.Conjecture199BJCompArcIndep
import ProofGen.Conjecture199.Conjecture199BJCompLemma5
import ProofGen.Conjecture199.Conjecture199BJCompCycleKit

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 7`: All-`L` Cross-Arc Killer (`u0 → w1` vs `u1 → w0`) (Module #223)

Generalizes `no_cross_arc_42_cone` from **Module #193** (`r = 3, L = 9` ONLY) to
**ALL `r ≥ 3`, ALL `L ≥ 7`, arbitrary off-cycle components of `G - (C ∪ H)`
(ZERO `hsingle` assumption, ZERO disjointness assumption between `A` and `B`)**:

- **`cone_false_of_u0w1_and_u1w0_arc`**:
  Given consecutive length-2 segment attachments `i0` (`pos 0`) and `a1` (`pos 3`),
  `h ∈ H` adjacent to both `cyc i0` and `cyc a1`, and ANY two arcs
  - `A : Arc G cyc H (cyc (cSucc i0)) (cyc (cSucc (cSucc a1)))` (`u0 → w1`),
  - `B : Arc G cyc H (cyc (cSucc a1)) (cyc (cPred a1))` (`u1 → w0`),
  we get `False`:
  1. If `A` and `B` share any vertex `z`, then `z ∉ C ∪ H` and splicing
     `A.p.takeUntil z` with `B.p.reverse.dropUntil z` yields an `Arc u0 → u1`,
     contradicting **`no_arc_between_succs_of_component` (#200)**!
  2. If `A` and `B` are vertex-disjoint, the two chains
     - `P : w0 — u0 — A — w1 — segC — i0 — h — a1` (length `≥ L - 1 > 1`),
     - `Q : a1 — u1 — B — w0` (length `≥ 2 > 1`)
     form a simple cycle of length `≥ L + 1 > L`, contradicting `hmax`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeAllLTwoArc

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompArcIndep
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma arc_mem_support_Cmem_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (B : Arc G cyc H u v) (hz : z ∈ B.p.support) (hzC : Cmem cyc z) :
    z = u ∨ z = v := by
  by_contra h; push Not at h
  exact (B.interior z hz h.1 h.2).1 hzC

private theorem nonempty_arc_of_inter_C {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v w x : Fin L}
    (hcyc : Function.Injective cyc)
    (A : Arc G cyc H (cyc u) (cyc v)) (B : Arc G cyc H (cyc w) (cyc x))
    (hduw : u ≠ w) (hdux : u ≠ x) (hdvw : v ≠ w) (hdvx : v ≠ x)
    {z : V} (hzA : z ∈ A.p.support) (hzB : z ∈ B.p.support) :
    Nonempty (Arc G cyc H (cyc u) (cyc x)) := by
  have hz_notC : ¬ Cmem cyc z := by
    intro hzC
    rcases arc_mem_support_Cmem_eq A hzA hzC with rfl | rfl <;>
      rcases arc_mem_support_Cmem_eq B hzB hzC with h | h
    · exact hduw (hcyc h)
    · exact hdux (hcyc h)
    · exact hdvw (hcyc h)
    · exact hdvx (hcyc h)
  have hz_ne_v : z ≠ cyc v := fun h => hz_notC ⟨v, h.symm⟩
  let p1 := A.p.takeUntil z hzA
  let p2 := B.p.dropUntil z hzB
  let q := (p1.append p2).toPath
  refine ⟨{ p := q.val, isPath := q.property, interior := ?_ }⟩
  intro y hy hyu hyx
  have h1 := Walk.support_toPath_subset_support (p1.append p2) hy
  rw [Walk.support_append] at h1
  rcases List.mem_append.mp h1 with hl | hr
  · have hyA : y ∈ A.p.support := Walk.support_takeUntil_subset_support A.p hzA hl
    have hyv : y ≠ cyc v := by
      intro he; subst he
      have hnd := A.isPath.support_nodup
      rw [← Walk.take_spec A.p hzA, Walk.support_append] at hnd
      have hv_in : cyc v ∈ (A.p.dropUntil z hzA).support := Walk.end_mem_support _
      have hv_tail : cyc v ∈ (A.p.dropUntil z hzA).support.tail := by
        rw [(Walk.cons_tail_support (A.p.dropUntil z hzA)).symm] at hv_in
        exact (List.mem_cons.mp hv_in).resolve_left hz_ne_v.symm
      exact (List.nodup_append.mp hnd).2.2 _ hl _ hv_tail rfl
    exact A.interior y hyA hyu hyv
  · have hyB : y ∈ B.p.support :=
      Walk.support_dropUntil_subset_support B.p hzB (List.mem_of_mem_tail hr)
    have hyw : y ≠ cyc w := by
      intro he; subst he
      have hnd := B.isPath.support_nodup
      rw [← Walk.take_spec B.p hzB, Walk.support_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ (Walk.start_mem_support _) _ hr rfl
    exact B.interior y hyB hyw hyx

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 7`:**
`A : Arc u0 → w1` and `B : Arc u1 → w0` are **mutually exclusive**
(zero disjointness hypothesis needed — intersections yield `Arc u0 → u1`,
contradicting Module #200!). -/
theorem cone_false_of_u0w1_and_u1w0_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a1 : Fin L} {h : V}
    (hi0_att : AttIdx G cyc H i0)
    (ha1_att : AttIdx G cyc H a1)
    (hL7 : 7 ≤ L)
    (hpos_a1 : pos i0 a1 = 3)
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (A : Arc G cyc H (cyc (cSucc i0)) (cyc (cSucc (cSucc a1))))
    (B : Arc G cyc H (cyc (cSucc a1)) (cyc (cPred a1))) :
    False := by
  have hL : 3 ≤ L := hmax.1.1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hsucc_lt : ∀ x : Fin L, pos i0 x + 1 < L → pos i0 (cSucc x) = pos i0 x + 1 := by
    intro x hlt; apply pos_cSucc_of_ne; intro he
    have := congrArg (pos i0) (congrArg cPred he); rw [cPred_cSucc] at this
    have := BJCompLemma5.pos_cPred_self hL i0; omega
  have hp_i0 : pos i0 i0 = 0 := pos_self i0
  have hp_u0 : pos i0 (cSucc i0) = 1 := pos_cSucc_self hL i0
  have hp_w0 : pos i0 (cPred a1) = 2 := by
    have := pos_cPred_of_ne (base := i0) (a := a1)
      (fun he => by rw [← he, hp_i0] at hpos_a1; omega)
    omega
  have hp_u1 : pos i0 (cSucc a1) = 4 := by
    have := hsucc_lt a1 (by omega); omega
  have hp_w1 : pos i0 (cSucc (cSucc a1)) = 5 := by
    have := hsucc_lt (cSucc a1) (by omega); omega
  have hu0_ne_u1 : cSucc i0 ≠ cSucc a1 := fun he => by
    have := congrArg (pos i0) he; omega
  have hu0_ne_w0 : cSucc i0 ≠ cPred a1 := fun he => by
    have := congrArg (pos i0) he; omega
  have hw1_ne_u1 : cSucc (cSucc a1) ≠ cSucc a1 := fun he => by
    have := congrArg (pos i0) he; omega
  have hw1_ne_w0 : cSucc (cSucc a1) ≠ cPred a1 := fun he => by
    have := congrArg (pos i0) he; omega
  have hi0_ne_a1 : i0 ≠ a1 := fun he => by
    have := congrArg (pos i0) he; rw [hp_i0, hpos_a1] at this; omega
  by_cases hdisj_AB : ∀ z ∈ A.p.support, z ∈ B.p.support → False
  · -- `P : w0 — u0 — A — w1 — segC — i0 — h — a1`
    -- `Q : a1 — u1 — B — w0`
    have hhw0 : G.Adj (cyc (cPred a1)) (cyc (cSucc i0)) := by
      have : cSucc (cSucc i0) = cPred a1 := pos_injective i0 (by
        rw [hsucc_lt (cSucc i0) (by omega)]; omega)
      rw [← this]; exact (hc.2.2 (cSucc i0)).symm
    let segC : G.Walk (cyc (cSucc (cSucc a1))) (cyc i0) := cycSegWalk hc (cSucc (cSucc a1)) i0
    have hsegC_len : segC.length = L - 5 := by
      rw [cycSegWalk_length]
      have hgt : pos i0 i0 < pos i0 (cSucc (cSucc a1)) := by omega
      have := fdist_eq_wrap_of_pos_gt i0 (cSucc (cSucc a1)) i0 hgt
      rw [hp_i0] at this; omega
    have hsegC_tail : ∀ z ∈ segC.support.tail,
        ∃ t : Fin L, z = cyc t ∧ (t = i0 ∨ 6 ≤ pos i0 t) := by
      intro z hz
      obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc (cSucc (cSucc a1)) i0 hz
      have hgt : pos i0 i0 < pos i0 (cSucc (cSucc a1)) := by omega
      have hpos := (mem_cycSegWalk_tail_pos_of_gt hc (base := i0) hgt).mp hz
      refine ⟨t, rfl, ?_⟩
      rcases hpos with ht | ht
      · exact Or.inr (by omega)
      · exact Or.inl (pos_injective i0 (by omega))
    let P_ch : Chain V G (cyc (cPred a1)) (cyc a1) :=
      Chain.cons (Walk.cons hhw0 Walk.nil)
        (Chain.cons A.p
          (Chain.cons segC
            (Chain.cons (Walk.cons h0h Walk.nil)
              (Chain.cons (Walk.cons ha1h.symm Walk.nil) (Chain.nil (cyc a1))))))
    let Q_ch : Chain V G (cyc a1) (cyc (cPred a1)) :=
      Chain.cons (Walk.cons (hc.2.2 a1) Walk.nil)
        (Chain.cons B.p (Chain.nil (cyc (cPred a1))))
    have hnot_H_end : ∀ k : Fin L, h ≠ cyc k := hdisj h hhH
    have htail_u0 : ∀ z ∈ (Walk.cons hhw0 Walk.nil).support.tail, z = cyc (cSucc i0) := by
      intro z hz; simpa using hz
    have htail_h : ∀ z ∈ (Walk.cons h0h Walk.nil).support.tail, z = h := by
      intro z hz; simpa using hz
    have htail_a1 : ∀ z ∈ (Walk.cons ha1h.symm Walk.nil).support.tail, z = cyc a1 := by
      intro z hz; simpa using hz
    have htail_u1 : ∀ z ∈ (Walk.cons (hc.2.2 a1) Walk.nil).support.tail, z = cyc (cSucc a1) := by
      intro z hz; simpa using hz
    have hA_tail : ∀ z ∈ A.p.support.tail,
        z = cyc (cSucc (cSucc a1)) ∨ (¬ Cmem cyc z ∧ z ∉ H) := by
      intro z hz
      have hne : z ≠ cyc (cSucc i0) := fun he => by
        subst he; have hnd := A.isPath.support_nodup
        rw [(Walk.cons_tail_support A.p).symm] at hnd
        exact (List.nodup_cons.mp hnd).1 hz
      by_cases hw : z = cyc (cSucc (cSucc a1))
      · exact Or.inl hw
      · exact Or.inr (A.interior z (List.mem_of_mem_tail hz) hne hw)
    have hB_tail : ∀ z ∈ B.p.support.tail,
        z = cyc (cPred a1) ∨ (¬ Cmem cyc z ∧ z ∉ H) := by
      intro z hz
      have hne : z ≠ cyc (cSucc a1) := fun he => by
        subst he; have hnd := B.isPath.support_nodup
        rw [(Walk.cons_tail_support B.p).symm] at hnd
        exact (List.nodup_cons.mp hnd).1 hz
      by_cases hw : z = cyc (cPred a1)
      · exact Or.inl hw
      · exact Or.inr (B.interior z (List.mem_of_mem_tail hz) hne hw)
    have hP_path : P_ch.AllPath := by
      refine ⟨?_, A.isPath, cycSegWalk_isPath hc (cSucc (cSucc a1)) i0, ?_, ?_, trivial⟩
      · exact Walk.IsPath.cons Walk.IsPath.nil (by
          simp only [Walk.support_nil, List.mem_singleton]
          exact hcyc.ne (Ne.symm hu0_ne_w0))
      · exact Walk.IsPath.cons Walk.IsPath.nil (by
          simp only [Walk.support_nil, List.mem_singleton]
          exact (hnot_H_end i0).symm)
      · exact Walk.IsPath.cons Walk.IsPath.nil (by
          simp only [Walk.support_nil, List.mem_singleton]
          exact hnot_H_end a1)
    have hQ_path : Q_ch.AllPath := by
      refine ⟨?_, B.isPath, trivial⟩
      exact Walk.IsPath.cons Walk.IsPath.nil (by
        simp only [Walk.support_nil, List.mem_singleton]
        exact hcyc.ne (fun he => by have := congrArg (pos i0) he; omega))
    have hP_pair : P_ch.PairTail := by
      dsimp only [P_ch, Chain.PairTail, Chain.tails]
      refine ⟨⟨⟨⟨⟨trivial, fun _ h => by simp at h⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro l hl z hz1 hz2
        simp only [List.mem_singleton] at hl; subst hl
        rw [htail_h z hz1] at hz2; exact hnot_H_end a1 (htail_a1 _ hz2)
      · intro l hl z hz1 hz2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · rw [htail_h z hz2] at hz1
          obtain ⟨t, ht_eq, _⟩ := hsegC_tail _ hz1; exact hnot_H_end t ht_eq
        · rw [htail_a1 z hz2] at hz1
          obtain ⟨t, ht_eq, ht⟩ := hsegC_tail _ hz1
          have := congrArg (pos i0) (hcyc ht_eq); rcases ht with rfl | h6 <;> omega
      · intro l hl z hz1 hz2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · obtain ⟨t, rfl, ht⟩ := hsegC_tail z hz2
          rcases hA_tail _ hz1 with he | ⟨hnc, _⟩
          · have := congrArg (pos i0) (hcyc he); rcases ht with rfl | h6 <;> omega
          · exact hnc ⟨t, rfl⟩
        · rw [htail_h z hz2] at hz1
          rcases hA_tail _ hz1 with he | ⟨_, hnh⟩
          · exact hnot_H_end (cSucc (cSucc a1)) he
          · exact hnh hhH
        · rw [htail_a1 z hz2] at hz1
          rcases hA_tail _ hz1 with he | ⟨hnc, _⟩
          · have := congrArg (pos i0) (hcyc he); omega
          · exact hnc ⟨a1, rfl⟩
      · intro l hl z hz1 hz2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · rw [htail_u0 z hz1] at hz2
          rcases hA_tail _ hz2 with he | ⟨hnc, _⟩
          · have := congrArg (pos i0) (hcyc he); omega
          · exact hnc ⟨cSucc i0, rfl⟩
        · rw [htail_u0 z hz1] at hz2
          obtain ⟨t, ht_eq, ht⟩ := hsegC_tail _ hz2
          have := congrArg (pos i0) (hcyc ht_eq); rcases ht with rfl | h6 <;> omega
        · rw [htail_u0 z hz1] at hz2; exact hnot_H_end (cSucc i0) (htail_h _ hz2).symm
        · rw [htail_u0 z hz1] at hz2
          have := congrArg (pos i0) (hcyc (htail_a1 _ hz2)); omega
    have hQ_pair : Q_ch.PairTail := by
      dsimp only [Q_ch, Chain.PairTail, Chain.tails]
      refine ⟨⟨trivial, fun _ h => by simp at h⟩, ?_⟩
      intro l hl z hz1 hz2
      simp only [List.mem_singleton] at hl; subst hl
      rw [htail_u1 z hz1] at hz2
      rcases hB_tail _ hz2 with he | ⟨hnc, _⟩
      · have := congrArg (pos i0) (hcyc he); omega
      · exact hnc ⟨cSucc a1, rfl⟩
    have hw0_not_P : cyc (cPred a1) ∉ P_ch.tails.flatten := by
      intro hmem
      simp only [P_ch, Chain.tails, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.mem_append] at hmem
      rcases hmem with h1 | h2 | h3 | h4 | h5
      · have := congrArg (pos i0) (hcyc (htail_u0 _ h1)); omega
      · rcases hA_tail _ h2 with he | ⟨hnc, _⟩
        · have := congrArg (pos i0) (hcyc he); omega
        · exact hnc ⟨cPred a1, rfl⟩
      · obtain ⟨t, ht_eq, ht⟩ := hsegC_tail _ h3
        have := congrArg (pos i0) (hcyc ht_eq); rcases ht with rfl | h6 <;> omega
      · exact hnot_H_end (cPred a1) (htail_h _ h4).symm
      · have := congrArg (pos i0) (hcyc (htail_a1 _ h5)); omega
    have ha1_not_Q : cyc a1 ∉ Q_ch.tails.flatten := by
      intro hmem
      simp only [Q_ch, Chain.tails, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · have := congrArg (pos i0) (hcyc (htail_u1 _ h1)); omega
      · rcases hB_tail _ h2 with he | ⟨hnc, _⟩
        · have := congrArg (pos i0) (hcyc he); omega
        · exact hnc ⟨a1, rfl⟩
    have hcross : ∀ u ∈ P_ch.tails, ∀ v ∈ Q_ch.tails, u.Disjoint v := by
      intro u hu v hv z hzu hzv
      simp only [P_ch, Chain.tails, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [Q_ch, Chain.tails, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · have hz_eq := htail_u1 z hzv
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · have := congrArg (pos i0) (hcyc ((htail_u0 _ hzu).symm.trans hz_eq)); omega
        · rw [hz_eq] at hzu
          rcases hA_tail _ hzu with he | ⟨hnc, _⟩
          · have := congrArg (pos i0) (hcyc he); omega
          · exact hnc ⟨cSucc a1, rfl⟩
        · rw [hz_eq] at hzu
          obtain ⟨t, ht_eq, ht⟩ := hsegC_tail _ hzu
          have := congrArg (pos i0) (hcyc ht_eq); rcases ht with rfl | h6 <;> omega
        · rw [hz_eq] at hzu
          exact hnot_H_end (cSucc a1) (htail_h _ hzu).symm
        · have := congrArg (pos i0) (hcyc ((htail_a1 _ hzu).symm.trans hz_eq)); omega
      · have hzB : z ∈ B.p.support := List.mem_of_mem_tail hzv
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · rw [htail_u0 z hzu] at hzB hzv
          rcases hB_tail _ hzv with he | ⟨hnc, _⟩
          · have := congrArg (pos i0) (hcyc he); omega
          · exact hnc ⟨cSucc i0, rfl⟩
        · exact hdisj_AB z (List.mem_of_mem_tail hzu) hzB
        · obtain ⟨t, rfl, ht⟩ := hsegC_tail z hzu
          rcases hB_tail _ hzv with he | ⟨hnc, _⟩
          · have := congrArg (pos i0) (hcyc he); rcases ht with rfl | h6 <;> omega
          · exact hnc ⟨t, rfl⟩
        · rw [htail_h z hzu] at hzB hzv
          rcases hB_tail _ hzv with he | ⟨_, hnh⟩
          · exact hnot_H_end (cPred a1) he
          · exact hnh hhH
        · rw [htail_a1 z hzu] at hzB hzv
          rcases hB_tail _ hzv with he | ⟨hnc, _⟩
          · have := congrArg (pos i0) (hcyc he); omega
          · exact hnc ⟨a1, rfl⟩
    have hAlen : 1 ≤ A.p.length := by
      by_contra hlt; have := hcyc (Walk.eq_of_length_eq_zero (by omega : A.p.length = 0))
      have := congrArg (pos i0) this; omega
    have hBlen : 1 ≤ B.p.length := by
      by_contra hlt; have := hcyc (Walk.eq_of_length_eq_zero (by omega : B.p.length = 0))
      have := congrArg (pos i0) this; omega
    have hPlen : L - 1 ≤ P_ch.totalLength := by
      dsimp only [P_ch, Chain.totalLength]
      simp only [Walk.length_cons, Walk.length_nil, hsegC_len]; omega
    have hQlen : 2 ≤ Q_ch.totalLength := by
      dsimp only [Q_ch, Chain.totalLength]
      simp only [Walk.length_cons, Walk.length_nil]; omega
    exact Chain.false_of_two_chains hmax P_ch Q_ch hP_path hQ_path hP_pair hQ_pair
      hw0_not_P ha1_not_Q hcross (by omega) (by omega) (by omega)
  · push Not at hdisj_AB
    obtain ⟨z, hzA, hzB⟩ := hdisj_AB
    obtain ⟨harc⟩ := nonempty_arc_of_inter_C hcyc A B.symm
      hu0_ne_w0 hu0_ne_u1 hw1_ne_w0 hw1_ne_u1 hzA (by simpa [Arc.symm] using hzB)
    exact (no_arc_between_succs_of_component hmax hconn hdisj hi0_ne_a1 hi0_att ha1_att).false harc

end ProofGen.Conjecture199.BJLemmaVConeAllLTwoArc
