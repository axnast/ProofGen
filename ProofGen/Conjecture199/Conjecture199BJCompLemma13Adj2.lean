import ProofGen.Conjecture199.Conjecture199BJCompLemma13Range
import ProofGen.Conjecture199.Conjecture199BJCompLemma5
import ProofGen.Conjecture199.Conjecture199BJCompLemma6
import ProofGen.Conjecture199.Conjecture199BJCompCycleKit

/-!
# WOWII Conjecture 199 — All-`r` Adjacent Length-2 Segments Obstruction (Module #164)

Generalizes Case 1 of Module #119 (`lemma13_r3_no_len8`) to **ALL `r ≥ 3` and ALL `L ≥ 8`**:

Suppose a longest cycle `cyc : Fin L → V` with connected off-cycle component `H` has:
- Two **adjacent** length-2 segments `(a1, u1, w1, b1)` and `(b1, u2, w2, b2)`
  (`pos a1 b1 = 3`, `pos a1 b2 = 6`, `b1` and `b2` attachments, `a1` attachment),
- A length-1 segment `(p, s, q)` in the remaining arc (`6 ≤ pos a1 p`, `pos a1 p + 2 ≤ L`,
  `p` attachment, `s = cSucc p`, `q = cSucc s`),
- The cross-edge **`G.Adj (cyc w1) (cyc u2)`**, and
- The attachment edge **`G.Adj (cyc b1) (cyc s)`**.

Then the spanning path
`b1 — s — q — (C[q, a1]) — u1 — w1 — u2 — w2 — b2 — (C[b2, p])`
visits **all `L` vertices of `cyc`** (length `L - 1`) and avoids `H`; completing it
with an `H`-path between the distinct attachments `b1` and `p` yields a cycle of
length `≥ L + 1 > L`, contradicting maximality!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13Adj2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`r` adjacent length-2 segments obstruction (Module #164):**
If two consecutive length-2 segments `(a1, u1, w1, b1)` and `(b1, u2, w2, b2)`
have the cross-edge `w1 ~ u2`, and some length-1 segment `(p, s, q)` in the
remaining arc `C[b2, a1]` has `b1 ~ s`, maximality of `cyc` is contradicted. -/
theorem false_of_adj_len2_and_len1_edge {G : SimpleGraph V} {L : ℕ}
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
    (hw1_u2 : G.Adj (cyc (cPred b1)) (cyc (cSucc b1)))
    (hb1_s : G.Adj (cyc b1) (cyc (cSucc p))) :
    False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hcyc_adj : ∀ i : Fin L, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hc.2.2 i
    simpa [cSucc_eq_next] using this
  let u1 : Fin L := cSucc a1
  let w1 : Fin L := cPred b1
  let u2 : Fin L := cSucc b1
  let w2 : Fin L := cPred b2
  let s : Fin L := cSucc p
  let q : Fin L := cSucc s
  -- Helper: `pos a1 (cSucc x) = pos a1 x + 1` whenever `pos a1 x + 1 < L`
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt
    apply pos_cSucc_of_ne
    intro he
    have hp := congrArg (pos a1) (congrArg cPred he)
    rw [cPred_cSucc] at hp
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  -- Exact positions relative to `a1`
  have pos_u1 : pos a1 u1 = 1 := pos_cSucc_self hL a1
  have pos_w1 : pos a1 w1 = 2 := by
    have hne : a1 ≠ b1 := by
      intro h; rw [← h, pos_self] at hp_b1; omega
    have := pos_cPred_of_ne (base := a1) (a := b1) hne
    change pos a1 (cPred b1) = 2
    omega
  have pos_u2 : pos a1 u2 = 4 := by
    have := hsucc_lt b1 (by omega)
    change pos a1 (cSucc b1) = 4
    omega
  have pos_w2 : pos a1 w2 = 5 := by
    have hne : a1 ≠ b2 := by
      intro h; rw [← h, pos_self] at hp_b2; omega
    have := pos_cPred_of_ne (base := a1) (a := b2) hne
    change pos a1 (cPred b2) = 5
    omega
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
  -- `b1 ≠ p`
  have hb1_ne_p : b1 ≠ p := by
    intro h
    have hp := congrArg (pos a1) h
    omega
  -- Adjacencies along the 4-vertex middle bridge `a1 - u1 - w1 - u2 - w2 - b2`
  have h_a1_u1 : G.Adj (cyc a1) (cyc u1) := hcyc_adj a1
  have h_u1_w1 : G.Adj (cyc u1) (cyc w1) := by
    have : cSucc u1 = w1 := by
      apply pos_injective a1
      have h := hsucc_lt u1 (by omega)
      omega
    rw [← this]; exact hcyc_adj u1
  have h_u2_w2 : G.Adj (cyc u2) (cyc w2) := by
    have : cSucc u2 = w2 := by
      apply pos_injective a1
      have h := hsucc_lt u2 (by omega)
      omega
    rw [← this]; exact hcyc_adj u2
  have h_w2_b2 : G.Adj (cyc w2) (cyc b2) := by
    have : cSucc w2 = b2 := cSucc_cPred b2
    rw [← this]; exact hcyc_adj w2
  -- Segments `W1' : q → a1` and `W2 : b2 → p`
  let W1' : G.Walk (cyc q) (cyc a1) := cycSegWalk hc q a1
  let W2 : G.Walk (cyc b2) (cyc p) := cycSegWalk hc b2 p
  let bridge : G.Walk (cyc a1) (cyc b2) :=
    Walk.cons h_a1_u1 (Walk.cons h_u1_w1 (Walk.cons hw1_u2
      (Walk.cons h_u2_w2 (Walk.cons h_w2_b2 Walk.nil))))
  let P2 : G.Walk (cyc b1) (cyc p) :=
    Walk.cons hb1_s (Walk.cons (hcyc_adj s) ((W1'.append bridge).append W2))
  -- Wait: simpler to construct `P2` via `Chain` or direct nodup check on support!
  have hbridge_sup : bridge.support = [cyc a1, cyc u1, cyc w1, cyc u2, cyc w2, cyc b2] := rfl
  have hW1_iff : ∀ t : Fin L, cyc t ∈ W1'.support ↔
      t = a1 ∨ (pos a1 q ≤ pos a1 t ∧ pos a1 t < L ∧ q ≠ a1) := by
    intro t
    rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, hltq⟩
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
          · rw [pos_self] at h2
            exact Or.inl (pos_injective a1 (by rw [pos_self]; omega))
      · rintro (rfl | ⟨h1, _, _⟩)
        · exact Or.inr (Or.inr (by rw [pos_self]))
        · rcases lt_or_eq_of_le h1 with hlt | heq
          · exact Or.inr (Or.inl hlt)
          · exact Or.inl (pos_injective a1 heq.symm)
  have hW2_iff : ∀ t : Fin L, cyc t ∈ W2.support ↔
      6 ≤ pos a1 t ∧ pos a1 t ≤ pos a1 p := by
    intro t
    have hle : pos a1 b2 ≤ pos a1 p := by omega
    have h := mem_cycSegWalk_of_pos_le hc hle (t := t)
    simpa [W2, hp_b2] using h
  -- Verify `P2.IsPath`
  have hP2_path : P2.IsPath := by
    refine Walk.IsPath.mk' ?_
    -- Show `P2.support.Nodup`
    have hW1p : W1'.IsPath := cycSegWalk_isPath hc q a1
    have hW2p : W2.IsPath := cycSegWalk_isPath hc b2 p
    have hbr_nd : bridge.support.Nodup := by
      rw [hbridge_sup]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, not_or, not_false_eq_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        (intro h; have hp := congrArg (pos a1) (hcyc h);
         simp only [pos_self, pos_u1, pos_w1, pos_u2, pos_w2, hp_b2] at hp; omega)
    have hW1_br_nd : (W1'.append bridge).support.Nodup := by
      rw [Walk.support_append]
      refine List.nodup_append.mpr ⟨hW1p.support_nodup, hbr_nd.tail, ?_⟩
      intro x hx1 y hx2 hxy
      subst hxy
      have hbrt : bridge.support.tail = [cyc u1, cyc w1, cyc u2, cyc w2, cyc b2] := rfl
      rw [hbrt] at hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with rfl | rfl | rfl | rfl | rfl
      · have h := (hW1_iff u1).mp hx1
        rcases h with he | ⟨hge, _, hne⟩
        · have := congrArg (pos a1) he; rw [pos_self] at this; omega
        · rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, _⟩
          · exact hne hqa
          · omega
      · have h := (hW1_iff w1).mp hx1
        rcases h with he | ⟨hge, _, hne⟩
        · have := congrArg (pos a1) he; rw [pos_self] at this; omega
        · rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, _⟩
          · exact hne hqa
          · omega
      · have h := (hW1_iff u2).mp hx1
        rcases h with he | ⟨hge, _, hne⟩
        · have := congrArg (pos a1) he; rw [pos_self] at this; omega
        · rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, _⟩
          · exact hne hqa
          · omega
      · have h := (hW1_iff w2).mp hx1
        rcases h with he | ⟨hge, _, hne⟩
        · have := congrArg (pos a1) he; rw [pos_self] at this; omega
        · rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, _⟩
          · exact hne hqa
          · omega
      · have h := (hW1_iff b2).mp hx1
        rcases h with he | ⟨hge, _, hne⟩
        · have := congrArg (pos a1) he; rw [pos_self] at this; omega
        · rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, _⟩
          · exact hne hqa
          · omega
    have hW12_nd : ((W1'.append bridge).append W2).support.Nodup := by
      rw [Walk.support_append]
      refine List.nodup_append.mpr ⟨hW1_br_nd, hW2p.support_nodup.tail, ?_⟩
      intro x hx1 y hx2 hxy
      subst hxy
      have hxC : Cmem cyc x := cycSegWalk_tail_mem_Cmem hc b2 p hx2
      obtain ⟨t, rfl⟩ := hxC
      have htW2 := (mem_cycSegWalk_tail_pos_of_le hc (base := a1) (by omega)
        (u := b2) (v := p) (t := t)).mp hx2
      rw [Walk.support_append] at hx1
      rcases List.mem_append.mp hx1 with h1 | h2
      · rcases (hW1_iff t).mp h1 with rfl | ⟨hge, _, hne⟩
        · rw [pos_self] at htW2; omega
        · rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, _⟩
          · exact hne hqa
          · omega
      · have hbrt : bridge.support.tail = [cyc u1, cyc w1, cyc u2, cyc w2, cyc b2] := rfl
        rw [hbrt] at h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with he | he | he | he | he <;>
          (have hp := congrArg (pos a1) (hcyc he); omega)
    have hmem_rest : ∀ t : Fin L, cyc t ∈ ((W1'.append bridge).append W2).support →
        t ≠ b1 ∧ t ≠ s := by
      intro t ht
      rw [Walk.support_append, Walk.support_append] at ht
      simp only [List.mem_append] at ht
      rcases ht with (h1 | h2) | h3
      · rcases (hW1_iff t).mp h1 with he | ⟨hge, _, hne⟩
        · subst he
          exact ⟨by intro h; rw [h] at hp_b1; rw [pos_self] at hp_b1; omega,
                 by intro h; rw [h] at pos_s; rw [pos_self] at pos_s; omega⟩
        · rcases pos_q_cases with ⟨hqa, _⟩ | ⟨hpq, _⟩
          · exact (hne hqa).elim
          · exact ⟨by intro he; rw [he] at hge; omega, by intro he; rw [he] at hge; omega⟩
      · have hbrt : bridge.support.tail = [cyc u1, cyc w1, cyc u2, cyc w2, cyc b2] := rfl
        rw [hbrt] at h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with he | he | he | he | he <;>
          (have hp := congrArg (pos a1) (hcyc he);
           exact ⟨by intro h; rw [h] at hp; omega, by intro h; rw [h] at hp; omega⟩)
      · have htW2 := (mem_cycSegWalk_tail_pos_of_le hc (base := a1) (by omega)
          (u := b2) (v := p) (t := t)).mp h3
        exact ⟨by intro h; rw [h] at htW2; omega, by intro h; rw [h] at htW2; omega⟩
    dsimp only [P2]
    rw [Walk.support_cons, Walk.support_cons]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hW12_nd⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with he | hm2
      · have hp := congrArg (pos a1) (hcyc he)
        rw [hp_b1, pos_s] at hp; omega
      · exact (hmem_rest b1 hm2).1 rfl
    · intro hm
      exact (hmem_rest s hm).2 rfl
  -- Verify `P2` visits every vertex of `cyc`
  have hall : ∀ i : Fin L, cyc i ∈ P2.support := by
    intro i
    dsimp only [P2]
    rw [Walk.support_cons, Walk.support_cons]
    have hltL : pos a1 i < L := pos_lt a1 i
    have hin_rest : cyc i ∈ ((W1'.append bridge).append W2).support ↔
        cyc i ∈ W1'.support ∨ cyc i ∈ bridge.support.tail ∨ cyc i ∈ W2.support.tail := by
      rw [Walk.support_append, Walk.support_append]
      simp only [List.mem_append, or_assoc]
    have hbrt : bridge.support.tail = [cyc u1, cyc w1, cyc u2, cyc w2, cyc b2] := rfl
    by_cases h0 : pos a1 i = 0
    · have hi : i = a1 := pos_injective a1 (by rw [h0, pos_self])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inl ((hW1_iff i).mpr (Or.inl hi)))))
    by_cases h1 : pos a1 i = 1
    · have hi : i = u1 := pos_injective a1 (by rw [h1, pos_u1])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inl (by rw [hbrt, hi]; simp)))))
    by_cases h2 : pos a1 i = 2
    · have hi : i = w1 := pos_injective a1 (by rw [h2, pos_w1])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inl (by rw [hbrt, hi]; simp)))))
    by_cases h3 : pos a1 i = 3
    · have hi : i = b1 := pos_injective a1 (by rw [h3, hp_b1])
      rw [hi]; exact List.mem_cons_self
    by_cases h4 : pos a1 i = 4
    · have hi : i = u2 := pos_injective a1 (by rw [h4, pos_u2])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inl (by rw [hbrt, hi]; simp)))))
    by_cases h5 : pos a1 i = 5
    · have hi : i = w2 := pos_injective a1 (by rw [h5, pos_w2])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inl (by rw [hbrt, hi]; simp)))))
    by_cases h6 : pos a1 i = 6
    · have hi : i = b2 := pos_injective a1 (by rw [h6, hp_b2])
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inl (by rw [hbrt, hi]; simp)))))
    by_cases hle_p : pos a1 i ≤ pos a1 p
    · have hgt6 : 6 < pos a1 i := by omega
      have hmem := (mem_cycSegWalk_tail_pos_of_le hc (base := a1) (by omega)
        (u := b2) (v := p) (t := i)).mpr ⟨by omega, hle_p⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hin_rest.mpr (Or.inr (Or.inr hmem))))
    by_cases hs_eq : pos a1 i = pos a1 p + 1
    · have hi : i = s := pos_injective a1 (by rw [hs_eq, pos_s])
      rw [hi]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · have hge_q : pos a1 p + 2 ≤ pos a1 i := by omega
      rcases pos_q_cases with ⟨_, heqL⟩ | ⟨hpq, _⟩
      · omega
      · have hmem := (hW1_iff i).mpr (Or.inr ⟨by omega, hltL, by
          intro h; rw [h, pos_self] at hpq; omega⟩)
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (hin_rest.mpr (Or.inl hmem)))
  -- Every vertex of `P2` lies on `cyc`, hence not in `H`
  have hnotH : ∀ z ∈ P2.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P2] at hz
    rw [Walk.support_cons, Walk.support_cons] at hz
    rcases List.mem_cons.mp hz with rfl | hz1
    · exact hdisj (cyc b1) hzH b1 rfl
    · rcases List.mem_cons.mp hz1 with rfl | hz2
      · exact hdisj (cyc s) hzH s rfl
      · rw [Walk.support_append, Walk.support_append] at hz2
        simp only [List.mem_append] at hz2
        rcases hz2 with (h1 | h2) | h3
        · obtain ⟨t, ht⟩ := cycSegWalk_mem_Cmem hc q a1 h1
          exact hdisj z hzH t ht.symm
        · have hbrt : bridge.support.tail = [cyc u1, cyc w1, cyc u2, cyc w2, cyc b2] := rfl
          rw [hbrt] at h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl | rfl | rfl <;> exact hdisj _ hzH _ rfl
        · obtain ⟨t, ht⟩ := cycSegWalk_tail_mem_Cmem hc b2 p h3
          exact hdisj z hzH t ht.symm
  exact ProofGen.Conjecture199.BJCompLemma5.false_of_spanning_path hmax hconn hdisj
    hb1_att hp_att hb1_ne_p P2 hP2_path hall hnotH

end ProofGen.Conjecture199.BJCompLemma13Adj2
