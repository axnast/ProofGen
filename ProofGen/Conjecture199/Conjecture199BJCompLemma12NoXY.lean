import ProofGen.Conjecture199.Conjecture199BJCompLemma12PrimeDisch

/-!
# WOWII Conjecture 199 — Lemma 12 / 12' `x ≠ y` Elimination (Module #178)

Eliminates `hxy : x ≠ y` from Module #176 (`BJCompLemma12Disch.lemma12_disch`)
and symmetrically eliminates `hyz : y ≠ z` from Module #177
(`BJCompLemma12PrimeDisch.lemma12'_disch`)!

**Key Lemma (`false_of_uw_crossing_len2`):**
If `fdist a b = 3` (so `u_1 = cSucc a`, `w_1 = cPred b`, `cSucc u_1 = w_1`),
`3 < pos a y`, `y ≠ cPred a`, `B1 : u_1 → y⁺`, and `B2 : w_1 → y`, then the
spanning chain
`b — C[b, y] — y — B2.symm — w_1 — u_1 — B1 — y⁺ — C[y⁺, a] — a`
covers all `L` vertices of `cyc` and avoids `H` (and `B1` and `B2.symm` cannot
share an interior vertex by `false_of_arc_share_interior_of_consec` since
`cSucc u_1 = w_1`!). Closing with an `H`-path between `a` and `b` yields a
cycle of length `≥ L + 1 > L`, contradicting maximality!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma12NoXY

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompArcSym
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJCompLemma12Disch
open ProofGen.Conjecture199.BJCompLemma12PrimeDisch
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **UW crossing obstruction on a length-2 segment (Module #178):**
For `fdist a b = 3`, `3 < pos a y`, `y ≠ cPred a`, arcs `u_1 → y⁺` and
`w_1 → y` contradict maximality of `cyc`. -/
theorem false_of_uw_crossing_len2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hfdist3 : fdist a b = 3)
    (hy_pos : 3 < pos a y)
    (hy_ne : y ≠ cPred a)
    (B1 : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc y)))
    (B2 : Arc G cyc H (cyc (cPred b)) (cyc y)) :
    False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hcyc_adj : ∀ i : Fin L, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hc.2.2 i; simpa [cSucc_eq_next] using this
  let u1 : Fin L := cSucc a
  let w1 : Fin L := cPred b
  let yp : Fin L := cSucc y
  have hpos_b : pos a b = 3 := hfdist3
  have hpos_u1 : pos a u1 = 1 := pos_cSucc_self hL a
  have hpos_w1 : pos a w1 = 2 := by
    have h := pos_cPred_of_ne (base := a) (a := b) hnext.ne
    change pos a (cPred b) = 2; omega
  have hcu1 : cSucc u1 = w1 := by
    apply pos_injective a
    have hne : cSucc u1 ≠ a := by
      intro he
      have := congrArg (pos a) (congrArg cPred he)
      rw [cPred_cSucc] at this
      have hp := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a
      have hlt := pos_lt a y
      omega
    have h := pos_cSucc_of_ne (base := a) (a := u1) hne
    change pos a (cSucc u1) = pos a u1 + 1 at h
    omega
  have hpos_yp : pos a yp = pos a y + 1 := by
    apply pos_cSucc_of_ne
    intro he
    have := congrArg cPred he
    rw [cPred_cSucc] at this
    exact hy_ne this
  have hlt_y : pos a y < L := pos_lt a y
  have hlt_yp : pos a yp < L := pos_lt a yp
  -- The 5-piece chain `b → C[b, y] → y → B2.symm → w1 → u1 → B1 → yp → C[yp, a] → a`
  let W1 : G.Walk (cyc b) (cyc y) := cycSegWalk hc b y
  let W2 : G.Walk (cyc y) (cyc w1) := B2.symm.p
  let W3 : G.Walk (cyc w1) (cyc u1) := Walk.cons ((hcu1 ▸ hcyc_adj u1).symm) Walk.nil
  let W4 : G.Walk (cyc u1) (cyc yp) := B1.p
  let W5 : G.Walk (cyc yp) (cyc a) := cycSegWalk hc yp a
  let C : Chain V G (cyc b) (cyc a) :=
    Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
      (Chain.cons W5 (Chain.nil (G := G) (cyc a))))))
  have hW1p : W1.IsPath := cycSegWalk_isPath hc b y
  have hW2p : W2.IsPath := B2.symm.isPath
  have hW3p : W3.IsPath := by
    have hne : cyc w1 ≠ cyc u1 := fun h => by
      have := congrArg (pos a) (hcyc h); omega
    exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hne])
  have hW4p : W4.IsPath := B1.isPath
  have hW5p : W5.IsPath := cycSegWalk_isPath hc yp a
  have hW1C : ∀ z ∈ W1.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc b y hz
  have hW5C : ∀ z ∈ W5.support.tail, Cmem cyc z :=
    fun z hz => cycSegWalk_tail_mem_Cmem hc yp a hz
  have hW1_iff : ∀ t : Fin L, cyc t ∈ W1.support.tail ↔ 3 < pos a t ∧ pos a t ≤ pos a y := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_le hc (base := a) (by omega : pos a b ≤ pos a y) (t := t)
    simpa [W1, hpos_b] using h
  have hW5_iff : ∀ t : Fin L, cyc t ∈ W5.support.tail ↔ pos a yp < pos a t ∨ pos a t = 0 := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_gt hc (base := a)
      (by rw [pos_self]; omega : pos a a < pos a yp) (t := t)
    simpa [W5, pos_self] using h
  have hW3_eq : W3.support.tail = [cyc u1] := rfl
  have hW1_ne_u1 : cyc u1 ∉ W1.support.tail := fun hm => by
    have := (hW1_iff u1).mp hm; omega
  have hW1_ne_w1 : cyc w1 ∉ W1.support.tail := fun hm => by
    have := (hW1_iff w1).mp hm; omega
  have hW1_ne_yp : cyc yp ∉ W1.support.tail := fun hm => by
    have := (hW1_iff yp).mp hm; omega
  have hW5_ne_u1 : cyc u1 ∉ W5.support.tail := fun hm => by
    have := (hW5_iff u1).mp hm; omega
  have hW5_ne_w1 : cyc w1 ∉ W5.support.tail := fun hm => by
    have := (hW5_iff w1).mp hm; omega
  have hW5_ne_y : cyc y ∉ W5.support.tail := fun hm => by
    have := (hW5_iff y).mp hm; omega
  have D12 : W1.support.tail.Disjoint W2.support.tail :=
    (arc_tail_disjoint_of_tail_C B2.symm ⟨w1, rfl⟩ hW1C hW1_ne_w1).symm
  have D13 : W1.support.tail.Disjoint W3.support.tail := by
    rw [hW3_eq, List.disjoint_left]
    intro z hz hm; rw [List.mem_singleton.mp hm] at hz; exact hW1_ne_u1 hz
  have D14 : W1.support.tail.Disjoint W4.support.tail :=
    (arc_tail_disjoint_of_tail_C B1 ⟨yp, rfl⟩ hW1C hW1_ne_yp).symm
  have D15 : W1.support.tail.Disjoint W5.support.tail := by
    refine cycle_walk_tails_disjoint_of hW1C hW5C ?_
    intro t h1 h5
    have p1 := (hW1_iff t).mp h1
    have p5 := (hW5_iff t).mp h5
    omega
  have D23 : W2.support.tail.Disjoint W3.support.tail := by
    rw [hW3_eq, List.disjoint_left]
    intro z hz hm; rw [List.mem_singleton.mp hm] at hz
    have hEq := arc_Cmem_of_mem_tail B2.symm ⟨w1, rfl⟩ hz ⟨u1, rfl⟩
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hpos_u1, hpos_w1] at hp; omega
  have D24 : W2.support.tail.Disjoint W4.support.tail := by
    refine arc_tail_disjoint_of_no_share_interior B2.symm B1 ⟨w1, rfl⟩ ⟨yp, rfl⟩ ?_ ?_
    · intro hEq
      have hp := congrArg (pos a) (hcyc hEq)
      change pos a w1 = pos a yp at hp
      omega
    · intro z hz2 hzy hzw hz4 hzu hzyp
      let B2' : Arc G cyc H (cyc (cSucc u1)) (cyc y) :=
        { p := B2.p.copy (congrArg cyc hcu1.symm) rfl
          isPath := by rw [Walk.isPath_copy]; exact B2.isPath
          interior := by
            intro v hv h1 h2
            rw [Walk.support_copy] at hv
            exact B2.interior v hv (by rwa [← congrArg cyc hcu1]) h2 }
      have hz2' : z ∈ B2'.p.support := by
        change z ∈ B2.symm.p.support at hz2
        dsimp only [Arc.symm] at hz2
        rw [Walk.support_reverse, List.mem_reverse] at hz2
        dsimp only [B2']
        rw [Walk.support_copy]
        exact hz2
      exact false_of_arc_share_interior_of_consec hmax
        B1 B2' hz4 hzu hzyp hz2' (by rwa [hcu1]) hzy
  have D25 : W2.support.tail.Disjoint W5.support.tail :=
    arc_tail_disjoint_of_tail_C B2.symm ⟨w1, rfl⟩ hW5C hW5_ne_w1
  have D34 : W3.support.tail.Disjoint W4.support.tail := by
    rw [hW3_eq, List.disjoint_left]
    intro z hz hm; rw [List.mem_singleton.mp hz] at hm
    exact start_not_mem_tail hW4p hm
  have D35 : W3.support.tail.Disjoint W5.support.tail := by
    rw [hW3_eq, List.disjoint_left]
    intro z hz hm; rw [List.mem_singleton.mp hz] at hm; exact hW5_ne_u1 hm
  have D45 : W4.support.tail.Disjoint W5.support.tail :=
    arc_tail_disjoint_of_tail_C B1 ⟨yp, rfl⟩ hW5C (start_not_mem_tail hW5p)
  have hAll : C.AllPath := ⟨hW1p, hW2p, hW3p, hW4p, hW5p, trivial⟩
  have hPair : C.PairTail :=
    chain5_pairTail W1 W2 W3 W4 W5 D12 D13 D14 D15 D23 D24 D25 D34 D35 D45
  have hsnot : cyc b ∉ C.tails.flatten := by
    intro hm
    rw [mem_tails5_iff] at hm
    rcases hm with h1 | h2 | h3 | h4 | h5
    · exact start_not_mem_tail hW1p h1
    · have hEq := arc_Cmem_of_mem_tail B2.symm ⟨w1, rfl⟩ h2 ⟨b, rfl⟩
      have hp := congrArg (pos a) (hcyc hEq)
      change pos a b = pos a w1 at hp; omega
    · rw [hW3_eq, List.mem_singleton] at h3
      have hp := congrArg (pos a) (hcyc h3)
      change pos a b = pos a u1 at hp; omega
    · have hEq := arc_Cmem_of_mem_tail B1 ⟨yp, rfl⟩ h4 ⟨b, rfl⟩
      have hp := congrArg (pos a) (hcyc hEq)
      change pos a b = pos a yp at hp; omega
    · have hp := (hW5_iff b).mp h5; omega
  have end_mem_tail : ∀ {p q : V} (w : G.Walk p q), p ≠ q → q ∈ w.support.tail := by
    intro p q w hne
    cases w with
    | nil => exact (hne rfl).elim
    | cons _ rest => simp [Walk.support_cons, rest.end_mem_support]
  have hcover : ∀ t : Fin L, cyc t = cyc b ∨ cyc t ∈ C.tails.flatten := by
    intro t
    by_cases h0 : pos a t = 0
    · exact Or.inr ((mem_tails5_iff _ _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ((hW5_iff t).mpr (Or.inr h0)))))))
    by_cases h1 : pos a t = 1
    · have ht : t = u1 := pos_injective a (by rw [h1, hpos_u1])
      exact Or.inr ((mem_tails5_iff _ _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inl (by rw [hW3_eq, ht]; simp)))))
    by_cases h2 : pos a t = 2
    · have ht : t = w1 := pos_injective a (by rw [h2, hpos_w1])
      exact Or.inr ((mem_tails5_iff _ _ _ _ _).mpr
        (Or.inr (Or.inl (by rw [ht]; exact end_mem_tail B2.symm.p (by
          intro hEq; have hp := congrArg (pos a) (hcyc hEq)
          change pos a y = pos a w1 at hp; omega)))))
    by_cases h3 : pos a t = 3
    · exact Or.inl (congrArg cyc (pos_injective a (by rw [h3, hpos_b])))
    by_cases hley : pos a t ≤ pos a y
    · exact Or.inr ((mem_tails5_iff _ _ _ _ _).mpr
        (Or.inl ((hW1_iff t).mpr ⟨by omega, hley⟩)))
    by_cases hyp_eq : pos a t = pos a yp
    · have ht : t = yp := pos_injective a hyp_eq
      exact Or.inr ((mem_tails5_iff _ _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl (by rw [ht]; exact end_mem_tail B1.p (by
          intro hEq; have hp := congrArg (pos a) (hcyc hEq)
          change pos a u1 = pos a yp at hp; omega)))))))
    · exact Or.inr ((mem_tails5_iff _ _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ((hW5_iff t).mpr (Or.inl (by omega))))))))
  have hnoH : ∀ z, z = cyc b ∨ z ∈ C.tails.flatten → z ∉ H := by
    intro z hz hzH
    rcases hz with rfl | hm
    · exact hdisj _ hzH b rfl
    · rw [mem_tails5_iff] at hm
      rcases hm with h1 | h2 | h3 | h4 | h5
      · exact cycSegWalk_support_not_mem_H hc hdisj b y z (List.mem_of_mem_tail h1) hzH
      · exact arc_support_not_mem_H_of_cycle_endpoints B2.symm
          ⟨y, rfl⟩ ⟨w1, rfl⟩ hdisj z (List.mem_of_mem_tail h2) hzH
      · rw [hW3_eq, List.mem_singleton] at h3
        exact hdisj z hzH u1 h3
      · exact arc_support_not_mem_H_of_cycle_endpoints B1
          ⟨u1, rfl⟩ ⟨yp, rfl⟩ hdisj z (List.mem_of_mem_tail h4) hzH
      · exact cycSegWalk_support_not_mem_H hc hdisj yp a z (List.mem_of_mem_tail h5) hzH
  exact false_of_spanning_chain hmax hconn hdisj hnext.att_b hnext.att_a hnext.ne.symm
    C hAll hPair hsnot hcover hnoH

/-- **Bigalke–Jung Lemma 12, with `hy_ne`, `hxl`, AND `hxy` eliminated (Module #178).** -/
theorem lemma12_no_xy {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfdist3 : fdist a b = 3)
    (Bx : Arc G cyc H (cyc (cSucc a)) (cyc x))
    (Bx' : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc x)))
    (B'' : Arc G cyc H (cyc (cPred b)) (cyc y))
    (hx_pos : 3 < pos a x) (hy_pos : 3 < pos a y)
    (hyU_succ : cyc (cSucc y) ∉ USucc G cyc H)
    (hyU : cyc y ∉ USucc G cyc H) (hyW : cyc y ∉ WPred G cyc H)
    (hx_ne : x ≠ cPred a) :
    False := by
  by_cases hxy : x = y
  · subst hxy
    have hy_ne : x ≠ cPred a := fun he =>
      hyW (he ▸ mem_WPred.mpr ⟨a, hnext.att_a, rfl⟩)
    exact false_of_uw_crossing_len2 hmax hconn hdisj hnext hfdist3 hy_pos hy_ne Bx' B''
  · exact lemma12_disch hmax hconn hdisj hnext halpha hfdist3 Bx Bx' B''
      hx_pos hy_pos hyU_succ hyU hyW hxy hx_ne

/-- **Bigalke–Jung Lemma 12', with `hz_ne`, `hyl`, AND `hyz` eliminated (Module #178).** -/
theorem lemma12'_no_yz {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b y z : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfdist3 : fdist a b = 3)
    (Bx : Arc G cyc H (cyc (cPred b)) (cyc y))
    (Bx' : Arc G cyc H (cyc (cPred b)) (cyc (cPred y)))
    (B'' : Arc G cyc H (cyc (cSucc a)) (cyc z))
    (hy_pos : 3 < fdist y b) (hz_pos : 3 < fdist z b)
    (hzW_succ : cyc (cPred z) ∉ WPred G cyc H)
    (hzW : cyc z ∉ WPred G cyc H) (hzU : cyc z ∉ USucc G cyc H)
    (hy_ne : y ≠ cSucc b) :
    False := by
  by_cases hyz : y = z
  · subst hyz
    have hmaxR : IsLongestCycle G L (revCyc cyc) := isLongestCycle_revCyc hmax
    have hdisjR : ∀ x ∈ H, ∀ k : Fin L, x ≠ revCyc cyc k := by
      intro x hx k hk; rw [revCyc_apply] at hk; exact hdisj x hx (revIdx k) hk
    have hnextR : IsNextAtt G (revCyc cyc) H (revIdx b) (revIdx a) := isNextAtt_revIdx hnext
    have hfdist3R : fdist (revIdx b) (revIdx a) = 3 := by rw [fdist_revIdx]; exact hfdist3
    have e1 : revCyc cyc (cSucc (revIdx b)) = cyc (cPred b) := by
      rw [revCyc_apply, revIdx_cSucc, revIdx_involutive]
    have e2 : revCyc cyc (cPred (revIdx a)) = cyc (cSucc a) := by
      rw [revCyc_apply, ← cSucc_revIdx, revIdx_involutive]
    have ey : revCyc cyc (revIdx y) = cyc y := by rw [revCyc_apply, revIdx_involutive]
    have eyp : revCyc cyc (cSucc (revIdx y)) = cyc (cPred y) := by
      rw [revCyc_apply, revIdx_cSucc, revIdx_involutive]
    have Bx'R : Arc G (revCyc cyc) H (revCyc cyc (cSucc (revIdx b)))
        (revCyc cyc (cSucc (revIdx y))) := by rw [e1, eyp]; exact arcRev Bx'
    have B''R : Arc G (revCyc cyc) H (revCyc cyc (cPred (revIdx a)))
        (revCyc cyc (revIdx y)) := by rw [e2, ey]; exact arcRev B''
    have hy_posR : 3 < pos (revIdx b) (revIdx y) := by
      change 3 < fdist (revIdx b) (revIdx y); rw [fdist_revIdx]; exact hy_pos
    have hy_neR : revIdx y ≠ cPred (revIdx b) := by
      intro h; apply hy_ne; apply revIdx_injective; rw [revIdx_cSucc]; exact h
    exact false_of_uw_crossing_len2 hmaxR hconn hdisjR hnextR hfdist3R hy_posR hy_neR Bx'R B''R
  · exact lemma12'_disch hmax hconn hdisj hnext halpha hfdist3 Bx Bx' B''
      hy_pos hz_pos hzW_succ hzW hzU hyz hy_ne

end ProofGen.Conjecture199.BJCompLemma12NoXY
