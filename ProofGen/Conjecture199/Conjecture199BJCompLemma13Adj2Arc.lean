import ProofGen.Conjecture199.Conjecture199BJCompLemma13Adj2U1W2
import ProofGen.Conjecture199.Conjecture199BJCompLemma13RangeMulti

/-!
# WOWII Conjecture 199 — Zero-`hsingle` Arc Generalizations of Modules #164 & #165 (Module #179)

Upgrades the edge-based adjacent length-2 obstructions from Modules #164 and #165
to **arbitrary `Arc`s** (either direct edges or paths through off-cycle components
of `G - (C ∪ H)`), removing the `hsingle` assumption needed to pair them with
Module #170 (`short_len_2r_add_2_cross_arc_multi`):

1. **`false_of_adj_len2_and_len1_arc`**:
   If two consecutive length-2 segments `(a1, u1, w1, b1)` and `(b1, u2, w2, b2)`
   have an arc `B : w1 → u2` and a length-1 segment `(p, s, q)` in `C[b2, a1]` has
   `b1 ~ s`, maximality of `cyc` is contradicted.
2. **`false_of_adj_len2_u1w2_arc_and_u2b2`**:
   If `B : u1 → w2` and `u2 ~ b2`, maximality of `cyc` is contradicted.
3. **`false_of_adj_len2_u1w2_arc_and_w1a1`**:
   If `B : u1 → w2` and `w1 ~ a1`, maximality of `cyc` is contradicted.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13Adj2Arc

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

/-- **Zero-`hsingle` arc upgrade of Module #164 (Module #179).** -/
theorem false_of_adj_len2_and_len1_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a1 b1 b2 p : Fin L}
    (hb1_att : AttIdx G cyc H b1)
    (hp_att : AttIdx G cyc H p)
    (hL8 : 8 ≤ L)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hp_lo : 6 ≤ pos a1 p)
    (hp_hi : pos a1 p + 2 ≤ L)
    (B : Arc G cyc H (cyc (cPred b1)) (cyc (cSucc b1)))
    (hb1_s : G.Adj (cyc b1) (cyc (cSucc p))) :
    False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hcyc_adj : ∀ i : Fin L, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hc.2.2 i; simpa [cSucc_eq_next] using this
  let u1 : Fin L := cSucc a1
  let w1 : Fin L := cPred b1
  let u2 : Fin L := cSucc b1
  let w2 : Fin L := cPred b2
  let s : Fin L := cSucc p
  let q : Fin L := cSucc s
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt
    apply pos_cSucc_of_ne
    intro he
    have hp := congrArg (pos a1) (congrArg cPred he)
    rw [cPred_cSucc] at hp
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  have pos_u1 : pos a1 u1 = 1 := pos_cSucc_self hL a1
  have pos_w1 : pos a1 w1 = 2 := by
    have hne : a1 ≠ b1 := by intro h; rw [← h, pos_self] at hp_b1; omega
    have := pos_cPred_of_ne (base := a1) (a := b1) hne
    change pos a1 (cPred b1) = 2; omega
  have pos_u2 : pos a1 u2 = 4 := by
    have := hsucc_lt b1 (by omega)
    change pos a1 (cSucc b1) = 4; omega
  have pos_w2 : pos a1 w2 = 5 := by
    have hne : a1 ≠ b2 := by intro h; rw [← h, pos_self] at hp_b2; omega
    have := pos_cPred_of_ne (base := a1) (a := b2) hne
    change pos a1 (cPred b2) = 5; omega
  have pos_s : pos a1 s = pos a1 p + 1 := hsucc_lt p (by omega)
  have pos_q_cases : (q = a1 ∧ pos a1 p + 2 = L) ∨
      (pos a1 q = pos a1 p + 2 ∧ pos a1 p + 2 < L) := by
    by_cases heq : pos a1 p + 2 = L
    · left
      refine ⟨?_, heq⟩
      have hiter : (next^[pos a1 p + 2]) a1 = q := by
        have h1 : pos a1 s + 1 = pos a1 p + 2 := by omega
        rw [← h1]
        change (next^[pos a1 s + 1]) a1 = cSucc s
        rw [cSucc_eq_next, Function.iterate_succ_apply']
        exact congrArg next (next_iter_fdist a1 s)
      apply Fin.ext
      have hval := congrArg Fin.val hiter
      rw [heq, next_iter_val, Nat.add_mod_right, Nat.mod_eq_of_lt a1.isLt] at hval
      exact hval.symm
    · right
      have h := hsucc_lt s (by omega)
      exact ⟨by change pos a1 (cSucc s) = pos a1 p + 2; omega, by omega⟩
  have hb1_ne_p : b1 ≠ p := by intro h; have hp := congrArg (pos a1) h; omega
  have h_a1_u1 : G.Adj (cyc a1) (cyc u1) := hcyc_adj a1
  have h_u1_w1 : G.Adj (cyc u1) (cyc w1) := by
    have : cSucc u1 = w1 := by apply pos_injective a1; have h := hsucc_lt u1 (by omega); omega
    rw [← this]; exact hcyc_adj u1
  have h_u2_w2 : G.Adj (cyc u2) (cyc w2) := by
    have : cSucc u2 = w2 := by apply pos_injective a1; have h := hsucc_lt u2 (by omega); omega
    rw [← this]; exact hcyc_adj u2
  have h_w2_b2 : G.Adj (cyc w2) (cyc b2) := by
    have : cSucc w2 = b2 := cSucc_cPred b2
    rw [← this]; exact hcyc_adj w2
  let W1' : G.Walk (cyc q) (cyc a1) := cycSegWalk hc q a1
  let W2 : G.Walk (cyc b2) (cyc p) := cycSegWalk hc b2 p
  let bTail : G.Walk (cyc u2) (cyc b2) := Walk.cons h_u2_w2 (Walk.cons h_w2_b2 Walk.nil)
  let bridge : G.Walk (cyc a1) (cyc b2) :=
    Walk.cons h_a1_u1 (Walk.cons h_u1_w1 (B.p.append bTail))
  let P2 : G.Walk (cyc b1) (cyc p) :=
    Walk.cons hb1_s (Walk.cons (hcyc_adj s) ((W1'.append bridge).append W2))
  have hW1_iff : ∀ t : Fin L, cyc t ∈ W1'.support ↔
      t = a1 ∨ (pos a1 q ≤ pos a1 t ∧ pos a1 t < L ∧ q ≠ a1) := by
    intro t
    rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, _⟩
    · subst hqa
      have hnil : W1' = Walk.nil := by
        rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
        simpa [W1'] using cycSegWalk_self hc q
      simp [hnil, hcyc.eq_iff]
    · have hgt : pos a1 a1 < pos a1 q := by rw [pos_self]; omega
      have hiff := mem_cycSegWalk_tail_pos_of_gt hc (base := a1) (u := q) (v := a1) hgt (t := t)
      have hcons : W1'.support = cyc q :: W1'.support.tail := (Walk.cons_tail_support W1').symm
      rw [hcons, List.mem_cons, hcyc.eq_iff, hiff]
      have hqne : q ≠ a1 := by intro h; rw [h, pos_self] at hpq; omega
      have htlt : pos a1 t < L := pos_lt a1 t
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨le_rfl, htlt, hqne⟩
        · rcases h with h1 | h2
          · exact Or.inr ⟨le_of_lt h1, htlt, hqne⟩
          · rw [pos_self] at h2; exact Or.inl (pos_injective a1 (by rw [pos_self]; omega))
      · rintro (rfl | ⟨h1, _, _⟩)
        · exact Or.inr (Or.inr (by rw [pos_self]))
        · rcases lt_or_eq_of_le h1 with hlt | heq
          · exact Or.inr (Or.inl hlt)
          · exact Or.inl (pos_injective a1 heq.symm)
  have hbr_tail_C : ∀ t : Fin L, cyc t ∈ bridge.support.tail →
      t = u1 ∨ t = w1 ∨ t = u2 ∨ t = w2 ∨ t = b2 := by
    intro t ht
    have hbt : bridge.support.tail = cyc u1 :: (B.p.append bTail).support := rfl
    rw [hbt, List.mem_cons] at ht
    rcases ht with he | hrest
    · exact Or.inl (hcyc he)
    · rw [Walk.support_append] at hrest
      rcases List.mem_append.mp hrest with hB | hT
      · rcases arc_mem_support_Cmem_eq B hB ⟨t, rfl⟩ with he | he
        · exact Or.inr (Or.inl (hcyc he))
        · exact Or.inr (Or.inr (Or.inl (hcyc he)))
      · have hTt : bTail.support.tail = [cyc w2, cyc b2] := rfl
        rw [hTt] at hT
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with he | he
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hcyc he))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hcyc he))))
  have hP2_path : P2.IsPath := by
    refine Walk.IsPath.mk' ?_
    have hbr_nd : bridge.support.Nodup := by
      have hBb_nd : (B.p.append bTail).support.Nodup := by
        rw [Walk.support_append]
        have hTt : bTail.support.tail = [cyc w2, cyc b2] := rfl
        refine List.nodup_append.mpr ⟨B.isPath.support_nodup, ?_, ?_⟩
        · rw [hTt]
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, and_true, not_false_eq_true]
          intro h; have hp := congrArg (pos a1) (hcyc h); omega
        · intro x hx1 y hx2 hxy; subst hxy
          rw [hTt] at hx2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
          have pw1' : pos a1 (cPred b1) = 2 := pos_w1
          have pu2' : pos a1 (cSucc b1) = 4 := pos_u2
          rcases hx2 with rfl | rfl <;>
            (rcases arc_mem_support_Cmem_eq B hx1 ⟨_, rfl⟩ with h | h <;>
              (have hp := congrArg (pos a1) (hcyc h);
               change pos a1 _ = pos a1 _ at hp;
               first | (rw [pw1'] at hp; omega) | (rw [pu2'] at hp; omega)))
      dsimp only [bridge]
      rw [Walk.support_cons, Walk.support_cons]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hBb_nd⟩⟩
      · intro hm
        rcases List.mem_cons.mp hm with he | hm2
        · have hp := congrArg (pos a1) (hcyc he); rw [pos_self, pos_u1] at hp; omega
        · rw [Walk.support_append] at hm2
          have pw1' : pos a1 (cPred b1) = 2 := pos_w1
          have pu2' : pos a1 (cSucc b1) = 4 := pos_u2
          rcases List.mem_append.mp hm2 with hB | hT
          · rcases arc_mem_support_Cmem_eq B hB ⟨a1, rfl⟩ with h | h <;>
              (have hp := congrArg (pos a1) (hcyc h);
               change pos a1 a1 = pos a1 _ at hp; rw [pos_self] at hp; omega)
          · have hTt : bTail.support.tail = [cyc w2, cyc b2] := rfl
            rw [hTt] at hT; simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
            rcases hT with h | h <;>
              (have hp := congrArg (pos a1) (hcyc h); rw [pos_self] at hp; omega)
      · intro hm
        have pw1' : pos a1 (cPred b1) = 2 := pos_w1
        have pu2' : pos a1 (cSucc b1) = 4 := pos_u2
        rw [Walk.support_append] at hm
        rcases List.mem_append.mp hm with hB | hT
        · rcases arc_mem_support_Cmem_eq B hB ⟨u1, rfl⟩ with h | h <;>
            (have hp := congrArg (pos a1) (hcyc h);
             change pos a1 u1 = pos a1 _ at hp; rw [pos_u1] at hp; omega)
        · have hTt : bTail.support.tail = [cyc w2, cyc b2] := rfl
          rw [hTt] at hT; simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
          rcases hT with h | h <;>
            (have hp := congrArg (pos a1) (hcyc h); omega)
    have hW1_br_nd : (W1'.append bridge).support.Nodup := by
      rw [Walk.support_append]
      refine List.nodup_append.mpr ⟨(cycSegWalk_isPath hc q a1).support_nodup, hbr_nd.tail, ?_⟩
      intro x hx1 y hx2 hxy; subst hxy
      obtain ⟨t, rfl⟩ := cycSegWalk_mem_Cmem hc q a1 hx1
      have hW := (hW1_iff t).mp hx1
      have hB := hbr_tail_C t hx2
      rcases hW with ht_eq | ⟨hge, _, hne⟩
      · subst ht_eq
        rcases hB with h | h | h | h | h <;>
          (have hp := congrArg (pos t) h;
           simp only [pos_self, pos_u1, pos_w1, pos_u2, pos_w2, hp_b2] at hp; omega)
      · rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, _⟩
        · exact hne hqa
        · rcases hB with rfl | rfl | rfl | rfl | rfl <;> omega
    have hW12_nd : ((W1'.append bridge).append W2).support.Nodup := by
      rw [Walk.support_append]
      refine List.nodup_append.mpr
        ⟨hW1_br_nd, (cycSegWalk_isPath hc b2 p).support_nodup.tail, ?_⟩
      intro x hx1 y hx2 hxy; subst hxy
      obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc b2 p hx2
      have htW2 := (mem_cycSegWalk_tail_pos_of_le hc (base := a1) (by omega)
        (u := b2) (v := p) (t := t)).mp hx2
      rw [Walk.support_append] at hx1
      rcases List.mem_append.mp hx1 with h1 | h2
      · rcases (hW1_iff t).mp h1 with rfl | ⟨hge, _, hne⟩
        · rw [pos_self] at htW2; omega
        · rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, _⟩
          · exact hne hqa
          · omega
      · rcases hbr_tail_C t h2 with rfl | rfl | rfl | rfl | rfl <;> omega
    have hmem_rest : ∀ t : Fin L, cyc t ∈ ((W1'.append bridge).append W2).support →
        t ≠ b1 ∧ t ≠ s := by
      intro t ht
      rw [Walk.support_append, Walk.support_append] at ht
      simp only [List.mem_append] at ht
      rcases ht with (h1 | h2) | h3
      · rcases (hW1_iff t).mp h1 with he | ⟨hge, _, hne⟩
        · subst he
          exact ⟨by intro h; rw [h, pos_self] at hp_b1; omega,
                 by intro h; rw [h, pos_self] at pos_s; omega⟩
        · rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, _⟩
          · exact (hne hqa).elim
          · exact ⟨by intro he; rw [he] at hge; omega, by intro he; rw [he] at hge; omega⟩
      · rcases hbr_tail_C t h2 with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by intro h; have := congrArg (pos a1) h; omega,
                 by intro h; have := congrArg (pos a1) h; omega⟩
      · have htW2 := (mem_cycSegWalk_tail_pos_of_le hc (base := a1) (by omega)
          (u := b2) (v := p) (t := t)).mp h3
        exact ⟨by intro h; rw [h] at htW2; omega, by intro h; rw [h] at htW2; omega⟩
    dsimp only [P2]
    rw [Walk.support_cons, Walk.support_cons]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hW12_nd⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with he | hm2
      · have hp := congrArg (pos a1) (hcyc he); rw [hp_b1, pos_s] at hp; omega
      · exact (hmem_rest b1 hm2).1 rfl
    · intro hm; exact (hmem_rest s hm).2 rfl
  have hall : ∀ i : Fin L, cyc i ∈ P2.support := by
    intro i
    dsimp only [P2]
    rw [Walk.support_cons, Walk.support_cons]
    have hltL : pos a1 i < L := pos_lt a1 i
    have hin_rest : cyc i ∈ ((W1'.append bridge).append W2).support ↔
        cyc i ∈ W1'.support ∨ cyc i ∈ bridge.support.tail ∨ cyc i ∈ W2.support.tail := by
      rw [Walk.support_append, Walk.support_append]
      simp only [List.mem_append, or_assoc]
    have hbt : bridge.support.tail = cyc u1 :: (B.p.append bTail).support := rfl
    have hTt : bTail.support.tail = [cyc w2, cyc b2] := rfl
    by_cases h0 : pos a1 i = 0
    · have hi : i = a1 := pos_injective a1 (by rw [h0, pos_self])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inl ((hW1_iff i).mpr (Or.inl hi)))))
    by_cases h1 : pos a1 i = 1
    · have hi : i = u1 := pos_injective a1 (by rw [h1, pos_u1])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inl (by rw [hbt, hi]; exact List.mem_cons_self)))))
    by_cases h2 : pos a1 i = 2
    · have hi : i = w1 := pos_injective a1 (by rw [h2, pos_w1])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inl (by
          rw [hbt, hi]; apply List.mem_cons_of_mem
          rw [Walk.support_append]
          exact List.mem_append_left _ (Walk.start_mem_support B.p))))))
    by_cases h3 : pos a1 i = 3
    · have hi : i = b1 := pos_injective a1 (by rw [h3, hp_b1])
      rw [hi]; exact List.mem_cons_self
    by_cases h4 : pos a1 i = 4
    · have hi : i = u2 := pos_injective a1 (by rw [h4, pos_u2])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inl (by
          rw [hbt, hi]; apply List.mem_cons_of_mem
          rw [Walk.support_append]
          exact List.mem_append_left _ (Walk.end_mem_support B.p))))))
    by_cases h5 : pos a1 i = 5
    · have hi : i = w2 := pos_injective a1 (by rw [h5, pos_w2])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inl (by
          rw [hbt, hi]; apply List.mem_cons_of_mem
          rw [Walk.support_append]
          exact List.mem_append_right _ (by rw [hTt]; simp))))))
    by_cases h6 : pos a1 i = 6
    · have hi : i = b2 := pos_injective a1 (by rw [h6, hp_b2])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inl (by
          rw [hbt, hi]; apply List.mem_cons_of_mem
          rw [Walk.support_append]
          exact List.mem_append_right _ (by rw [hTt]; simp))))))
    by_cases hle_p : pos a1 i ≤ pos a1 p
    · have hmem := (mem_cycSegWalk_tail_pos_of_le hc (base := a1) (by omega)
        (u := b2) (v := p) (t := i)).mpr ⟨by omega, hle_p⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inr hmem))))
    by_cases hs_eq : pos a1 i = pos a1 p + 1
    · have hi : i = s := pos_injective a1 (by rw [hs_eq, pos_s])
      rw [hi]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases pos_q_cases with ⟨_, heqL⟩ | ⟨hpq, _⟩
      · omega
      · have hmem := (hW1_iff i).mpr (Or.inr ⟨by omega, hltL, by
          intro h; rw [h, pos_self] at hpq; omega⟩)
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (hin_rest.mpr (Or.inl hmem)))
  have hnotH : ∀ z ∈ P2.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P2] at hz
    rw [Walk.support_cons, Walk.support_cons] at hz
    rcases List.mem_cons.mp hz with rfl | hz1
    · exact hdisj _ hzH b1 rfl
    · rcases List.mem_cons.mp hz1 with rfl | hz2
      · exact hdisj _ hzH s rfl
      · rw [Walk.support_append, Walk.support_append] at hz2
        simp only [List.mem_append] at hz2
        rcases hz2 with (h1 | h2) | h3
        · obtain ⟨t, ht⟩ := cycSegWalk_mem_Cmem hc q a1 h1
          exact hdisj z hzH t ht.symm
        · have hbt : bridge.support.tail = cyc u1 :: (B.p.append bTail).support := rfl
          rw [hbt, List.mem_cons] at h2
          rcases h2 with rfl | hrest
          · exact hdisj _ hzH u1 rfl
          · rw [Walk.support_append] at hrest
            rcases List.mem_append.mp hrest with hB | hT
            · exact arc_support_not_mem_H_of_cycle_endpoints B ⟨w1, rfl⟩ ⟨u2, rfl⟩
                hdisj z hB hzH
            · have hTt : bTail.support.tail = [cyc w2, cyc b2] := rfl
              rw [hTt] at hT
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
              rcases hT with rfl | rfl <;> exact hdisj _ hzH _ rfl
        · obtain ⟨t, ht⟩ := cycSegWalk_tail_mem_Cmem hc b2 p h3
          exact hdisj z hzH t ht.symm
  exact ProofGen.Conjecture199.BJCompLemma5.false_of_spanning_path hmax hconn hdisj
    hb1_att hp_att hb1_ne_p P2 hP2_path hall hnotH

/-- **Zero-`hsingle` arc upgrade of Module #165 (`u1 → w2` + `u2 ~ b2`, Module #179).** -/
theorem false_of_adj_len2_u1w2_arc_and_u2b2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a1 b1 b2 : Fin L}
    (hb1_att : AttIdx G cyc H b1)
    (ha1_att : AttIdx G cyc H a1)
    (hL6 : 6 ≤ L)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : (L = 6 ∧ b2 = a1) ∨ (6 < L ∧ pos a1 b2 = 6))
    (B : Arc G cyc H (cyc (cSucc a1)) (cyc (cPred b2)))
    (hu2_b2 : G.Adj (cyc (cSucc b1)) (cyc b2)) :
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
  have hb1_ne_a1 : b1 ≠ a1 := by intro h; rw [h, pos_self] at hp_b1; omega
  have h_b1_w1 : G.Adj (cyc b1) (cyc w1) := by
    have : cSucc w1 = b1 := cSucc_cPred b1
    exact (this ▸ hcyc_adj w1).symm
  have h_w1_u1 : G.Adj (cyc w1) (cyc u1) := by
    have : cSucc u1 = w1 := by apply pos_injective a1; have h := hsucc_lt u1 (by omega); omega
    exact (this ▸ hcyc_adj u1).symm
  have h_w2_u2 : G.Adj (cyc w2) (cyc u2) := by
    have : cSucc u2 = w2 := by apply pos_injective a1; have h := hsucc_lt u2 (by omega); omega
    exact (this ▸ hcyc_adj u2).symm
  let Wtail : G.Walk (cyc b2) (cyc a1) := cycSegWalk hc b2 a1
  let mid : G.Walk (cyc w2) (cyc b2) := Walk.cons h_w2_u2 (Walk.cons hu2_b2 Walk.nil)
  let P2 : G.Walk (cyc b1) (cyc a1) :=
    Walk.cons h_b1_w1 (Walk.cons h_w1_u1 ((B.p.append mid).append Wtail))
  have hWtail_pos : ∀ t : Fin L, cyc t ∈ Wtail.support.tail →
      6 < pos a1 t ∨ t = a1 := by
    intro t ht
    rcases hp_b2 with ⟨_, hba⟩ | ⟨_, hb2⟩
    · subst hba
      have hnil : Wtail = Walk.nil := by
        rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
        simpa [Wtail] using cycSegWalk_self hc b2
      simp [hnil] at ht
    · have hgt : pos a1 a1 < pos a1 b2 := by rw [pos_self]; omega
      have h := (mem_cycSegWalk_tail_pos_of_gt hc (base := a1) (u := b2) (v := a1) hgt (t := t)).mp ht
      rcases h with h1 | h2
      · exact Or.inl (by omega)
      · rw [pos_self] at h2; exact Or.inr (pos_injective a1 (by rw [pos_self]; omega))
  have hP2_path : P2.IsPath := by
    refine Walk.IsPath.mk' ?_
    have hBm_nd : (B.p.append mid).support.Nodup := by
      rw [Walk.support_append]
      have hmt : mid.support.tail = [cyc u2, cyc b2] := rfl
      refine List.nodup_append.mpr ⟨B.isPath.support_nodup, ?_, ?_⟩
      · rw [hmt]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_false_eq_true]
        intro h; have hp := congrArg (pos a1) (hcyc h)
        rcases hp_b2 with ⟨_, hba⟩ | ⟨_, hb2⟩
        · rw [hba, pos_self] at hp; omega
        · omega
      · intro x hx1 y hx2 hxy; subst hxy
        rw [hmt] at hx2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
        rcases hx2 with rfl | rfl <;>
          (rcases arc_mem_support_Cmem_eq B hx1 ⟨_, rfl⟩ with h | h <;>
            (have hp := congrArg (pos a1) (hcyc h);
             change pos a1 _ = pos a1 _ at hp;
             have hu1' : pos a1 (cSucc a1) = 1 := pos_u1;
             have hw2' : pos a1 (cPred b2) = 5 := pos_w2;
             have hu2' : pos a1 (cSucc b1) = 4 := pos_u2;
             rcases hp_b2 with ⟨_, hba⟩ | ⟨_, hb2⟩
             · subst hba
               simp only [pos_self, hu1', hw2'] at hp; omega
             · omega))
    have hrest_nd : ((B.p.append mid).append Wtail).support.Nodup := by
      rw [Walk.support_append]
      refine List.nodup_append.mpr
        ⟨hBm_nd, (cycSegWalk_isPath hc b2 a1).support_nodup.tail, ?_⟩
      intro x hx1 y hx2 hxy; subst hxy
      obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc b2 a1 hx2
      have ht := hWtail_pos t hx2
      rw [Walk.support_append] at hx1
      rcases List.mem_append.mp hx1 with hB | hM
      · have hu1' : pos a1 (cSucc a1) = 1 := pos_u1
        have hw2' : pos a1 (cPred b2) = 5 := pos_w2
        rcases arc_mem_support_Cmem_eq B hB ⟨t, rfl⟩ with h | h <;>
          (have hp := congrArg (pos a1) (hcyc h);
           rcases ht with hgt | ht0
           · omega
           · rw [ht0, pos_self] at hp; omega)
      · have hmt : mid.support.tail = [cyc u2, cyc b2] := rfl
        rw [hmt] at hM; simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        have hu2' : pos a1 u2 = 4 := pos_u2
        rcases hM with h | h <;>
          (have hp := congrArg (pos a1) (hcyc h);
           rcases hp_b2 with ⟨_, hba⟩ | ⟨_, hb2⟩
           · subst hba
             have hnil : Wtail = Walk.nil := by
               rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
               simpa [Wtail] using cycSegWalk_self hc b2
             simp [hnil] at hx2
           · rcases ht with hgt | ht0 <;>
               (try rw [ht0] at hp; try rw [pos_self] at hp; try rw [hu2'] at hp) <;> omega)
    have hmem_rest : ∀ t : Fin L, cyc t ∈ ((B.p.append mid).append Wtail).support →
        t ≠ b1 ∧ t ≠ w1 := by
      intro t ht
      rw [Walk.support_append] at ht
      rcases List.mem_append.mp ht with h1 | h2
      · rw [Walk.support_append] at h1
        rcases List.mem_append.mp h1 with hB | hM
        · have hu1' : pos a1 (cSucc a1) = 1 := pos_u1
          have hw2' : pos a1 (cPred b2) = 5 := pos_w2
          rcases arc_mem_support_Cmem_eq B hB ⟨t, rfl⟩ with h | h <;>
            (have hp := congrArg (pos a1) (hcyc h);
             exact ⟨by intro he; rw [he] at hp; omega, by intro he; rw [he] at hp; omega⟩)
        · have hmt : mid.support.tail = [cyc u2, cyc b2] := rfl
          rw [hmt] at hM; simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h <;>
            (have hp := congrArg (pos a1) (hcyc h);
             rcases hp_b2 with ⟨_, hba⟩ | ⟨_, hb2⟩
             · try rw [hba, pos_self] at hp
               exact ⟨by intro he; rw [he] at hp; omega, by intro he; rw [he] at hp; omega⟩
             · exact ⟨by intro he; rw [he] at hp; omega, by intro he; rw [he] at hp; omega⟩)
      · rcases hWtail_pos t h2 with hgt | rfl
        · exact ⟨by intro he; rw [he] at hgt; omega, by intro he; rw [he] at hgt; omega⟩
        · exact ⟨by intro he; rw [he, pos_self] at hp_b1; omega,
                 by intro he; rw [he, pos_self] at pos_w1; omega⟩
    dsimp only [P2]
    rw [Walk.support_cons, Walk.support_cons]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hrest_nd⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with he | hm2
      · have hp := congrArg (pos a1) (hcyc he); omega
      · exact (hmem_rest b1 hm2).1 rfl
    · intro hm; exact (hmem_rest w1 hm).2 rfl
  have hall : ∀ i : Fin L, cyc i ∈ P2.support := by
    intro i
    dsimp only [P2]
    rw [Walk.support_cons, Walk.support_cons]
    have hmt : mid.support.tail = [cyc u2, cyc b2] := rfl
    have hin : cyc i ∈ ((B.p.append mid).append Wtail).support ↔
        cyc i ∈ B.p.support ∨ cyc i ∈ mid.support.tail ∨ cyc i ∈ Wtail.support.tail := by
      rw [Walk.support_append, Walk.support_append]
      simp only [List.mem_append, or_assoc]
    by_cases h0 : pos a1 i = 0
    · have hi : i = a1 := pos_injective a1 (by rw [h0, pos_self])
      have hin0 : cyc i ∈ ((B.p.append mid).append Wtail).support := by
        rcases hp_b2 with ⟨_, hba⟩ | ⟨_, hb2⟩
        · exact hin.mpr (Or.inr (Or.inl (by rw [hmt, hi, ← hba]; simp)))
        · have hgt : pos a1 a1 < pos a1 b2 := by rw [pos_self]; omega
          exact hin.mpr (Or.inr (Or.inr (by
            rw [hi]
            exact (mem_cycSegWalk_tail_pos_of_gt hc (base := a1) hgt (t := a1)).mpr
              (Or.inr le_rfl))))
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hin0)
    by_cases h1 : pos a1 i = 1
    · have hi : i = u1 := pos_injective a1 (by rw [h1, pos_u1])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin.mpr (Or.inl (hi ▸ Walk.start_mem_support B.p))))
    by_cases h2 : pos a1 i = 2
    · have hi : i = w1 := pos_injective a1 (by rw [h2, pos_w1])
      rw [hi]; exact List.mem_cons_of_mem _ List.mem_cons_self
    by_cases h3 : pos a1 i = 3
    · have hi : i = b1 := pos_injective a1 (by rw [h3, hp_b1])
      rw [hi]; exact List.mem_cons_self
    by_cases h4 : pos a1 i = 4
    · have hi : i = u2 := pos_injective a1 (by rw [h4, pos_u2])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin.mpr (Or.inr (Or.inl (by rw [hmt, hi]; simp)))))
    by_cases h5 : pos a1 i = 5
    · have hi : i = w2 := pos_injective a1 (by rw [h5, pos_w2])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin.mpr (Or.inl (hi ▸ Walk.end_mem_support B.p))))
    · rcases hp_b2 with ⟨h6, _⟩ | ⟨_, hb2⟩
      · have := pos_lt a1 i; omega
      · by_cases h6 : pos a1 i = 6
        · have hi : i = b2 := pos_injective a1 (by rw [h6, hb2])
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hin.mpr (Or.inr (Or.inl (by rw [hmt, hi]; simp)))))
        · have hgt : pos a1 a1 < pos a1 b2 := by rw [pos_self]; omega
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hin.mpr (Or.inr (Or.inr
              ((mem_cycSegWalk_tail_pos_of_gt hc (base := a1) hgt (t := i)).mpr
                (Or.inl (by omega)))))))
  have hnotH : ∀ z ∈ P2.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P2] at hz
    rw [Walk.support_cons, Walk.support_cons] at hz
    rcases List.mem_cons.mp hz with rfl | hz1
    · exact hdisj _ hzH b1 rfl
    · rcases List.mem_cons.mp hz1 with rfl | hz2
      · exact hdisj _ hzH w1 rfl
      · rw [Walk.support_append, Walk.support_append] at hz2
        simp only [List.mem_append] at hz2
        rcases hz2 with (hB | hM) | hW
        · exact arc_support_not_mem_H_of_cycle_endpoints B ⟨u1, rfl⟩ ⟨w2, rfl⟩
            hdisj z hB hzH
        · have hmt : mid.support.tail = [cyc u2, cyc b2] := rfl
          rw [hmt] at hM; simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with rfl | rfl <;> exact hdisj _ hzH _ rfl
        · obtain ⟨t, ht⟩ := cycSegWalk_tail_mem_Cmem hc b2 a1 hW
          exact hdisj z hzH t ht.symm
  exact ProofGen.Conjecture199.BJCompLemma5.false_of_spanning_path hmax hconn hdisj
    hb1_att ha1_att hb1_ne_a1 P2 hP2_path hall hnotH

end ProofGen.Conjecture199.BJCompLemma13Adj2Arc
