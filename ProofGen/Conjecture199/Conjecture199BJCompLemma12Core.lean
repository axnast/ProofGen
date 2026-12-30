import ProofGen.Conjecture199.Conjecture199BJCompLemma12
import ProofGen.Conjecture199.Conjecture199BJCompLemma12Detour
import ProofGen.Conjecture199.Conjecture199BJCompLemma11CaseI

/-!
# WOWII Conjecture 199 - Bigalke-Jung Lemma 12 core (Module #79, rewritten)

The geometric core of Bigalke-Jung Lemma 12: two arcs from `u_1` to consecutive
vertices `x, x^+` of a later segment contradict maximality, via the path
`P = C^-[v_l,w_1], B'', C^-[y,u_l], (u_l,y^+), C[y^+,v_1]`, replacement of the
edge `x x^+` by the detour through `u_1`, and an `H`-path closing `a` to `l`.
Also contains the adjacency step (`exists_adj_succ_y_w1`): the successor `y^+`
of the target of the `w_1`-arc `B''` is adjacent to some `u_l` on the open arc
`C(w_1, y)`, by Lemma 2(3).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma12Core

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma12
open ProofGen.Conjecture199.BJCompLemma12Detour
open ProofGen.Conjecture199.BJCompLemma11CaseI
open ProofGen.Conjecture199.BJCompAlphaKit
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma14
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 12, geometric core:** two arcs from `u_1` to consecutive
vertices `x, x^+` of a later segment contradict maximality, via the path
`P = C^-[v_l,w_1], B'', C^-[y,u_l], (u_l,y^+), C[y^+,v_1]`, replacement of the
edge `x x^+` by the detour through `u_1`, and an `H`-path closing `a` to `l`. -/
theorem false_of_two_u1_arcs_later_segment {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b l x y : Fin L}
    (hnext : IsNextAtt G cyc H a b) (hfdist3 : fdist a b = 3)
    (hl_att : AttIdx G cyc H l)
    (Bx : Arc G cyc H (cyc (cSucc a)) (cyc x))
    (Bx' : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc x)))
    (B'' : Arc G cyc H (cyc (cPred b)) (cyc y))
    (hadj : G.Adj (cyc (cSucc y)) (cyc (cSucc l)))
    (hx_pos : 3 < pos a x) (hy_pos : 3 < pos a y)
    (hl_pos1 : 3 < pos a (cSucc l)) (hl_pos2 : pos a (cSucc l) < pos a y)
    (hxl : x ≠ l) (hxy : x ≠ y) (hy_ne : y ≠ cPred a) (hx_ne : x ≠ cPred a) :
    False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have ha_att : AttIdx G cyc H a := hnext.att_a
  have hb_att : AttIdx G cyc H b := hnext.att_b
  have hpos_b : pos a b = 3 := hfdist3
  have hpos_succ_l : pos a (cSucc l) = pos a l + 1 :=
    (pos_cSucc_att hmax hconn hdisj ha_att hl_att).1
  have hpos_succ_a : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hpos_aa : pos a a = 0 := pos_self a
  have hpos_pb : pos a (cPred b) = 2 := by
    have h := pos_cPred_of_ne (base := a) (a := b) hnext.ne
    omega
  have hpos_succ_y : pos a (cSucc y) = pos a y + 1 := by
    have hcy_ne_a : cSucc y ≠ a := by
      intro hEq
      have hy_eq : y = cPred a := by
        have h := congrArg cPred hEq
        simpa [cPred_cSucc] using h
      exact hy_ne hy_eq
    exact pos_cSucc_of_ne (base := a) (a := y) hcy_ne_a
  have hpos_succ_x : pos a (cSucc x) = pos a x + 1 := by
    have hcx_ne_a : cSucc x ≠ a := by
      intro hEq
      have hx_eq : x = cPred a := by
        have h := congrArg cPred hEq
        simpa [cPred_cSucc] using h
      exact hx_ne hx_eq
    exact pos_cSucc_of_ne (base := a) (a := x) hcx_ne_a
  have hpos_succ2 : pos a (cSucc (cSucc a)) = 2 := by
    have e1 : (ProofGen.Conjecture199.next^[2]) a = cSucc (cSucc a) := by
      simp only [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply,
        Function.iterate_one, ← cSucc_eq_next]
    have e2 : (ProofGen.Conjecture199.next^[fdist a (cSucc (cSucc a))]) a =
        (ProofGen.Conjecture199.next^[2]) a := by
      rw [next_iter_fdist, e1]
    have hfd : fdist a (cSucc (cSucc a)) = 2 :=
      (next_iter_eq_iff (fdist_lt a _) (by omega)).mp e2
    exact hfd
  have hcsucc2_eq : cSucc (cSucc a) = cPred b := by
    apply pos_injective a
    rw [hpos_succ2, hpos_pb]
  -- the five pieces of `P`
  set P1 : G.Walk (cyc l) (cyc (cPred b)) :=
    (cycSegWalk hc (cPred b) l).reverse with hP1def
  set P2 : G.Walk (cyc (cPred b)) (cyc y) := B''.p with hP2def
  set P3 : G.Walk (cyc y) (cyc (cSucc l)) :=
    (cycSegWalk hc (cSucc l) y).reverse with hP3def
  set P4 : G.Walk (cyc (cSucc l)) (cyc (cSucc y)) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hadj.symm).p with hP4def
  set P5 : G.Walk (cyc (cSucc y)) (cyc a) :=
    cycSegWalk hc (cSucc y) a with hP5def
  have hP1p : P1.IsPath := (cycSegWalk_isPath hc _ _).reverse
  have hP2p : P2.IsPath := B''.isPath
  have hP3p : P3.IsPath := (cycSegWalk_isPath hc _ _).reverse
  have hP4p : P4.IsPath := by
    simpa [hP4def] using (Arc.of_adj (G := G) (cyc := cyc) (H := H) hadj.symm).isPath
  have hP5p : P5.IsPath := cycSegWalk_isPath hc _ _
  -- tail characterisations
  have hP1 : ∀ t : Fin L, cyc t ∈ P1.support.tail ↔
      pos a (cPred b) ≤ pos a t ∧ pos a t < pos a l := by
    intro t
    have h := mem_cycSegWalk_reverse_tail_pos_of_le (cyc := cyc) hc (base := a)
      (u := cPred b) (v := l) (t := t) (by omega)
    simpa [hP1def] using h
  have hP3 : ∀ t : Fin L, cyc t ∈ P3.support.tail ↔
      pos a (cSucc l) ≤ pos a t ∧ pos a t < pos a y := by
    intro t
    have h := mem_cycSegWalk_reverse_tail_pos_of_le (cyc := cyc) hc (base := a)
      (u := cSucc l) (v := y) (t := t) (le_of_lt hl_pos2)
    simpa [hP3def] using h
  have hP5 : ∀ t : Fin L, cyc t ∈ P5.support.tail ↔
      pos a (cSucc y) < pos a t ∨ pos a t ≤ pos a a := by
    intro t
    have h := mem_cycSegWalk_tail_pos_of_gt (cyc := cyc) hc (base := a)
      (u := cSucc y) (v := a) (t := t) (by
        rw [pos_self]
        omega)
    simpa [hP5def] using h
  have hP2C : ∀ {z : V}, z ∈ P2.support.tail → Cmem cyc z → z = cyc y := by
    intro z hz hzC
    exact arc_Cmem_of_mem_tail B'' ⟨y, rfl⟩ (by simpa [hP2def] using hz) hzC
  have hP1C : ∀ z ∈ P1.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_reverse_tail_mem_Cmem hc _ _ (by simpa [hP1def] using hz)
  have hP3C : ∀ z ∈ P3.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_reverse_tail_mem_Cmem hc _ _ (by simpa [hP3def] using hz)
  have hP5C : ∀ z ∈ P5.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc _ _ (by simpa [hP5def] using hz)
  have hP4C : ∀ z ∈ P4.support.tail, Cmem cyc z := by
    intro z hz
    have hz_eq : z = cyc (cSucc y) :=
      (BJCompLemma10.mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H)
        hadj.symm (z := z)).mp (by simpa [hP4def] using hz)
    exact hz_eq ▸ ⟨cSucc y, rfl⟩
  -- pairwise tail disjointness for `P`
  have hd12 : P1.support.tail.Disjoint P2.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have heq : z = cyc y := hP2C hz2 (hP1C z hz1)
    subst heq
    have h := (hP1 y).mp hz1
    omega
  have hd13 : P1.support.tail.Disjoint P3.support.tail :=
    tail_disjoint_of_preds hcyc hP1C hP1 hP3 (fun t h1 h2 => by
      obtain ⟨h11, h12⟩ := h1
      obtain ⟨h21, h22⟩ := h2
      omega)
  have hd14 : P1.support.tail.Disjoint P4.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz4
    have hz_eq : z = cyc (cSucc y) :=
      (BJCompLemma10.mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H)
        hadj.symm (z := z)).mp (by simpa [hP4def] using hz4)
    subst hz_eq
    have h := (hP1 (cSucc y)).mp hz1
    obtain ⟨h1, h2⟩ := h
    have e1 : pos a l < pos a y := by
      have sp1 : pos a l + 1 < pos a y := by
        rw [← hpos_succ_l]
        exact hl_pos2
      exact Nat.lt_of_succ_lt sp1
    have e2 : pos a y < pos a (cSucc y) := by
      rw [hpos_succ_y]
      exact Nat.lt_succ_self _
    exact lt_irrefl _ ((h2.trans e1).trans e2)
  have hd15 : P1.support.tail.Disjoint P5.support.tail :=
    tail_disjoint_of_preds hcyc hP1C hP1 hP5 (fun t h1 h2 => by
      obtain ⟨h11, h12⟩ := h1
      have s1 : pos a l + 1 < pos a y := by
        rw [← hpos_succ_l]
        exact hl_pos2
      have s2 : pos a y < pos a (cSucc y) := by
        rw [hpos_succ_y]
        exact Nat.lt_succ_self _
      have key : pos a t < pos a (cSucc y) :=
        ((h12.trans (Nat.lt_succ_self _)).trans s1).trans s2
      rcases h2 with h2 | h2
      · exact lt_asymm key h2
      · rw [pos_self] at h2
        have hle2 : (2 : ℕ) ≤ 0 := by
          have := h11.trans h2
          rwa [hpos_pb] at this
        exact absurd hle2 (by decide))
  have hd23 : P2.support.tail.Disjoint P3.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz3
    have heq : z = cyc y := hP2C hz2 (hP3C z hz3)
    subst heq
    have h := (hP3 y).mp hz3
    obtain ⟨h1, h2⟩ := h
    exact lt_irrefl _ h2
  have hd24 : P2.support.tail.Disjoint P4.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz4
    have hz_eq : z = cyc (cSucc y) :=
      (BJCompLemma10.mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H)
        hadj.symm (z := z)).mp (by simpa [hP4def] using hz4)
    subst hz_eq
    have heq : cyc (cSucc y) = cyc y := hP2C hz2 ⟨cSucc y, rfl⟩
    have hp := congrArg (pos a) (hcyc heq)
    rw [hpos_succ_y] at hp
    exact Nat.succ_ne_self _ hp
  have hd25 : P2.support.tail.Disjoint P5.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz5
    have heq : z = cyc y := hP2C hz2 (hP5C z hz5)
    subst heq
    have h := (hP5 y).mp hz5
    rcases h with h | h
    · rw [hpos_succ_y] at h
      exact Nat.not_succ_le_self _ (le_of_lt h)
    · rw [pos_self] at h
      exact absurd (hy_pos.trans_le h) (by decide)
  have hd34 : P3.support.tail.Disjoint P4.support.tail := by
    rw [List.disjoint_left]
    intro z hz3 hz4
    have hz_eq : z = cyc (cSucc y) :=
      (BJCompLemma10.mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H)
        hadj.symm (z := z)).mp (by simpa [hP4def] using hz4)
    subst hz_eq
    have h := (hP3 (cSucc y)).mp hz3
    obtain ⟨h1, h2⟩ := h
    rw [hpos_succ_y] at h2
    exact Nat.not_succ_le_self _ (le_of_lt h2)
  have hd35 : P3.support.tail.Disjoint P5.support.tail :=
    tail_disjoint_of_preds hcyc hP3C hP3 hP5 (fun t h1 h2 => by
      obtain ⟨h11, h12⟩ := h1
      have e2 : pos a y < pos a (cSucc y) := by
        rw [hpos_succ_y]
        exact Nat.lt_succ_self _
      rcases h2 with h2 | h2
      · exact lt_asymm (h12.trans e2) h2
      · rw [pos_self] at h2
        exact absurd (hl_pos1.trans_le (h11.trans h2)) (by decide))
  have hd45 : P4.support.tail.Disjoint P5.support.tail := by
    rw [List.disjoint_left]
    intro z hz4 hz5
    have hz_eq : z = cyc (cSucc y) :=
      (BJCompLemma10.mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H)
        hadj.symm (z := z)).mp (by simpa [hP4def] using hz4)
    subst hz_eq
    exact start_not_mem_tail hP5p hz5
  -- assemble `P`
  set Pchain : Chain V G (cyc l) (cyc a) :=
    Chain.cons P1 (Chain.cons P2 (Chain.cons P3 (Chain.cons P4
      (Chain.cons P5 (Chain.nil (G := G) (cyc a)))))) with hPchaindef
  have hAll : Pchain.AllPath := ⟨hP1p, hP2p, hP3p, hP4p, hP5p, trivial⟩
  have hPair : Pchain.PairTail :=
    chain5_pairTail P1 P2 P3 P4 P5 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45
  have hsnot : cyc l ∉ Pchain.tails.flatten := by
    rw [hPchaindef, mem_tails5_iff]
    rintro (h | h | h | h | h)
    · have hh := (hP1 l).mp h
      exact lt_irrefl _ hh.2
    · have heq : cyc l = cyc y := hP2C h ⟨l, rfl⟩
      have hp := congrArg (pos a) (hcyc heq)
      have e1 : pos a l < pos a y := by
        have sp1 : pos a l + 1 < pos a y := by
          rw [← hpos_succ_l]
          exact hl_pos2
        exact Nat.lt_of_succ_lt sp1
      rw [hp] at e1
      exact lt_irrefl _ e1
    · have hh := (hP3 l).mp h
      rw [hpos_succ_l] at hh
      exact Nat.not_succ_le_self _ hh.1
    · have hz_eq : cyc l = cyc (cSucc y) :=
        (BJCompLemma10.mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H)
          hadj.symm (z := cyc l)).mp (by simpa [hP4def] using h)
      have hp := congrArg (pos a) (hcyc hz_eq)
      rw [hpos_succ_y] at hp
      have e1 : pos a l < pos a y := by
        have sp1 : pos a l + 1 < pos a y := by
          rw [← hpos_succ_l]
          exact hl_pos2
        exact Nat.lt_of_succ_lt sp1
      rw [hp] at e1
      exact Nat.not_succ_le_self _ (le_of_lt e1)
    · have hh := (hP5 l).mp h
      rcases hh with hh | hh
      · have e1 : pos a l < pos a y := by
          have sp1 : pos a l + 1 < pos a y := by
            rw [← hpos_succ_l]
            exact hl_pos2
          exact Nat.lt_of_succ_lt sp1
        have e2 : pos a y < pos a (cSucc y) := by
          rw [hpos_succ_y]
          exact Nat.lt_succ_self _
        exact lt_irrefl _ ((hh.trans e1).trans e2)
      · have h0 : pos a l = 0 := Nat.eq_zero_of_le_zero (by rwa [pos_self] at hh)
        have hl_eq : l = a := pos_injective a (by rw [pos_self]; exact h0)
        rw [hl_eq, hpos_succ_a] at hl_pos1
        exact absurd hl_pos1 (by decide)
  have hPpath : Pchain.toWalk.IsPath :=
    Chain.toWalk_isPath_of_pairTail Pchain hAll hPair hsnot
  set P : G.Walk (cyc l) (cyc a) := Pchain.toWalk with hPdef
  -- `u_1` is not on `P`, and `P` meets `H` nowhere
  have hu1_notin_P : cyc (cSucc a) ∉ P.support := by
    intro hmem
    have hmem' : cyc (cSucc a) ∈ Pchain.toWalk.support.tail ∨
        cyc (cSucc a) = cyc l := by
      have h := Walk.cons_tail_support Pchain.toWalk
      rw [← h] at hmem
      rw [List.mem_cons] at hmem
      rcases hmem with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    rcases hmem' with h1 | h1
    · rw [Pchain.support_tail_toWalk, hPchaindef, mem_tails5_iff] at h1
      rcases h1 with h | h | h | h | h
      · have hh := (hP1 (cSucc a)).mp h
        rw [hpos_pb, hpos_succ_a] at hh
        exact absurd hh.1 (by decide)
      · have heq : cyc (cSucc a) = cyc y := hP2C h ⟨cSucc a, rfl⟩
        have hp := congrArg (pos a) (hcyc heq)
        rw [hpos_succ_a] at hp
        rw [← hp] at hy_pos
        exact absurd hy_pos (by decide)
      · have hh := (hP3 (cSucc a)).mp h
        rw [hpos_succ_a] at hh
        exact absurd (hl_pos1.trans_le hh.1) (by decide)
      · have hz_eq : cyc (cSucc a) = cyc (cSucc y) :=
          (BJCompLemma10.mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H)
            hadj.symm (z := cyc (cSucc a))).mp (by simpa [hP4def] using h)
        have hp := congrArg (pos a) (hcyc hz_eq)
        rw [hpos_succ_a, hpos_succ_y] at hp
        have h0 : pos a y = 0 := by omega
        rw [h0] at hy_pos
        exact absurd hy_pos (by decide)
      · have hh := (hP5 (cSucc a)).mp h
        rcases hh with hh | hh
        · rw [hpos_succ_a, hpos_succ_y] at hh
          exact absurd hh (by omega)
        · rw [hpos_succ_a, pos_self] at hh
          exact absurd hh (by decide)
    · have h2 : l = cSucc a := hcyc h1.symm
      have hp := congrArg (pos a) h2
      rw [hpos_succ_a] at hp
      have h3 : pos a (cSucc l) = 2 := by rw [hpos_succ_l, hp]
      omega
  have hPpath' : P.IsPath := by
    rw [hPdef]
    exact hPpath
  -- lengths of the pieces and of `P`
  have hlenP1 : P1.length = pos a l - 2 := by
    rw [hP1def, Walk.length_reverse, cycSegWalk_length]
    have hh := fdist_eq_sub_of_pos_le a (cPred b) l (by rw [hpos_pb]; omega)
    rw [hh, hpos_pb]
  have hlenP3 : P3.length = pos a y - pos a (cSucc l) := by
    rw [hP3def, Walk.length_reverse, cycSegWalk_length]
    exact fdist_eq_sub_of_pos_le a (cSucc l) y (le_of_lt hl_pos2)
  have hlenP4 : P4.length = 1 := by simp [hP4def, Arc.of_adj]
  have hlenP5 : P5.length = L - pos a (cSucc y) := by
    rw [hP5def, cycSegWalk_length]
    have hh := fdist_eq_wrap_of_pos_gt a (cSucc y) a (by
      rw [pos_self, hpos_succ_y]; omega)
    rw [hh, pos_self]
    omega
  have hPeq : P = P1.append (P2.append (P3.append (P4.append
      (P5.append Walk.nil)))) := by
    rw [hPdef, hPchaindef]
    rfl
  have hPlen : P.length = L - 3 + B''.p.length := by
    have e : P.length =
        P1.length + P2.length + P3.length + P4.length + P5.length := by
      rw [hPeq]
      simp only [Walk.length_append, Walk.length_nil, add_zero]
      omega
    rw [e, hlenP1, hlenP3, hlenP4, hlenP5, hP2def]
    have hlt1 := pos_lt a (cSucc y)
    omega
  have hBlen1ge : 1 ≤ B''.p.length := by
    apply isPath_one_le_length_of_ne B''.isPath
    intro hEq
    have hp := congrArg (pos a) (hcyc hEq)
    rw [hpos_pb] at hp
    omega
  -- the closing `H`-path from `a` to `l`
  have hl_ne_a : a ≠ l := by
    intro hEq
    have hp := congrArg (pos a) hEq
    rw [hpos_aa] at hp
    omega
  obtain ⟨W, z0, hz0supp, hz0a, hz0l, _⟩ :=
    exists_HPath hcyc hconn hdisj ha_att hl_att hl_ne_a
  have hWlen : 2 ≤ W.p.length := HPath.length_ge_two W hz0supp hz0a hz0l
  -- `P` meets `H` nowhere on its tail
  have hPnoH : ∀ z ∈ P.support.tail, z ∉ H := by
    intro z hz hzH
    rw [hPdef, Pchain.support_tail_toWalk, hPchaindef, mem_tails5_iff] at hz
    rcases hz with h | h | h | h | h
    · obtain ⟨t, ht⟩ := hP1C z h
      exact hdisj z hzH t ht.symm
    · by_cases hz_eq : z = cyc y
      · subst hz_eq
        exact hdisj _ hzH y rfl
      · have hzS : z ∈ B''.p.support :=
          List.mem_of_mem_tail (by simpa [hP2def] using h)
        have hne1 : z ≠ cyc (cPred b) := by
          intro he
          subst he
          apply start_not_mem_tail B''.isPath
          simpa [hP2def] using h
        exact (B''.mem_support_interior hzS hne1 hz_eq).2 hzH
    · obtain ⟨t, ht⟩ := hP3C z h
      exact hdisj z hzH t ht.symm
    · have hz_eq : z = cyc (cSucc y) :=
        (BJCompLemma10.mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H)
          hadj.symm (z := z)).mp (by simpa [hP4def] using h)
      subst hz_eq
      exact hdisj _ hzH (cSucc y) rfl
    · obtain ⟨t, ht⟩ := hP5C z h
      exact hdisj z hzH t ht.symm
  have hdisjPW : P.support.tail.Disjoint W.p.support.tail := by
    rw [List.disjoint_left]
    intro z hzP hzW
    have hzWmem : z ∈ W.p.support := List.mem_of_mem_tail hzW
    by_cases hza : z = cyc a
    · exact start_not_mem_tail W.isPath (hza ▸ hzW)
    by_cases hzl : z = cyc l
    · subst hzl
      exact start_not_mem_tail hPpath' hzP
    · exact hPnoH z hzP (W.interior_H z hzWmem hza hzl)
  by_cases hB2 : 2 ≤ B''.p.length
  · -- Case `|B''| ≥ 2`: `P` together with `W` is already too long.
    have hCycle : (P.append W.p).IsCycle :=
      hPpath'.isCycle_append W.isPath hdisjPW (Or.inl (by omega))
    exact false_of_cycleWalk_gt hmax hCycle (by
      rw [Walk.length_append]
      omega)
  · -- Case `|B''| = 1`: replace the edge `x x^+` on `P` by the detour.
    have hBlen1 : B''.p.length = 1 := by omega
    -- support inclusions for the pieces into `P`
    have hsub_append : ∀ {a b c : V} {p : G.Walk a b} {q : G.Walk b c} {z : V},
        z ∈ q.support → z ∈ (p.append q).support := by
      intro a b c p q z hz
      by_cases hz_eq : z = b
      · subst hz_eq
        rw [Walk.support_append]
        exact List.mem_append_left _ (Walk.end_mem_support p)
      · rw [Walk.support_append]
        refine List.mem_append_right _ ?_
        have hcons := Walk.cons_tail_support q
        rw [← hcons] at hz
        exact (List.mem_cons.mp hz).resolve_left hz_eq
    have hsub1 : ∀ {z : V}, z ∈ P1.support → z ∈ P.support := by
      intro z hz
      rw [hPeq, Walk.support_append]
      exact List.mem_append_left _ hz
    have hsub2 : ∀ {z : V}, z ∈ P2.support → z ∈ P.support := by
      intro z hz
      have s1 : z ∈ (P2.append (P3.append (P4.append
          (P5.append Walk.nil)))).support := by
        rw [Walk.support_append]
        exact List.mem_append_left _ hz
      have s2 : z ∈ (P1.append (P2.append (P3.append (P4.append
          (P5.append Walk.nil))))).support := hsub_append s1
      rwa [← hPeq] at s2
    have hsub3 : ∀ {z : V}, z ∈ P3.support → z ∈ P.support := by
      intro z hz
      have s1 : z ∈ (P3.append (P4.append (P5.append Walk.nil))).support := by
        rw [Walk.support_append]
        exact List.mem_append_left _ hz
      have s2 : z ∈ (P2.append (P3.append (P4.append
          (P5.append Walk.nil)))).support := hsub_append s1
      have s3 : z ∈ (P1.append (P2.append (P3.append (P4.append
          (P5.append Walk.nil))))).support := hsub_append s2
      rwa [← hPeq] at s3
    have hsub5 : ∀ {z : V}, z ∈ P5.support → z ∈ P.support := by
      intro z hz
      have s0 : z ∈ (P5.append Walk.nil).support := by
        rw [Walk.support_append]
        exact List.mem_append_left _ hz
      have s1 : z ∈ (P4.append (P5.append Walk.nil)).support :=
        hsub_append s0
      have s2 : z ∈ (P3.append (P4.append (P5.append Walk.nil))).support :=
        hsub_append s1
      have s3 : z ∈ (P2.append (P3.append (P4.append
          (P5.append Walk.nil)))).support := hsub_append s2
      have s4 : z ∈ (P1.append (P2.append (P3.append (P4.append
          (P5.append Walk.nil))))).support := hsub_append s3
      rwa [← hPeq] at s4
    -- every cycle vertex except `u_1` lies on `P`
    have hmemP : ∀ {t : Fin L}, t ≠ cSucc a → cyc t ∈ P.support := by
      intro t ht
      have hpos_t : pos a t ≠ 1 := by
        intro h1
        apply ht
        apply pos_injective a
        rw [h1]
        exact (pos_cSucc_self hL a).symm
      have hltL := pos_lt a t
      by_cases h0 : pos a t = 0
      · have ht_eq : t = a := pos_injective a (by rw [h0, pos_self])
        subst ht_eq
        exact hsub5 (Walk.end_mem_support P5)
      by_cases hle1 : pos a t ≤ pos a l
      · by_cases hlt1 : pos a t < pos a l
        · exact hsub1 (List.mem_of_mem_tail ((hP1 t).mpr
            ⟨by rw [hpos_pb]; omega, hlt1⟩))
        · have ht_eq : t = l := pos_injective a (by omega)
          subst ht_eq
          exact Walk.start_mem_support P
      by_cases hlt2 : pos a t < pos a y
      · exact hsub3 (List.mem_of_mem_tail ((hP3 t).mpr ⟨by omega, hlt2⟩))
      by_cases heq2 : pos a t = pos a y
      · have ht_eq : t = y := pos_injective a heq2
        subst ht_eq
        exact hsub2 (Walk.end_mem_support P2)
      by_cases heq3 : pos a t = pos a (cSucc y)
      · have ht_eq : t = cSucc y := pos_injective a heq3
        subst ht_eq
        exact hsub5 (Walk.start_mem_support P5)
      · exact hsub5 (List.mem_of_mem_tail ((hP5 t).mpr (Or.inl (by omega))))
    have hxP : cyc x ∈ P.support := by
      apply hmemP
      intro hEq
      have hp := congrArg (pos a) hEq
      rw [hpos_succ_a] at hp
      omega
    have hx'P : cyc (cSucc x) ∈ P.support := by
      apply hmemP
      intro hEq
      have hp := congrArg (pos a) hEq
      rw [hpos_succ_a, hpos_succ_x] at hp
      omega
    -- edge inclusions into `P`
    have hedge1 : ∀ {e : Sym2 V}, e ∈ P1.edges → e ∈ P.edges := by
      intro e he
      rw [hPeq, Walk.edges_append]
      exact List.mem_append_left _ he
    have hedge3 : ∀ {e : Sym2 V}, e ∈ P3.edges → e ∈ P.edges := by
      intro e he
      rw [hPeq, Walk.edges_append, Walk.edges_append, Walk.edges_append]
      exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ he))
    have hedge5 : ∀ {e : Sym2 V}, e ∈ P5.edges → e ∈ P.edges := by
      intro e he
      rw [hPeq, Walk.edges_append, Walk.edges_append, Walk.edges_append,
        Walk.edges_append, Walk.edges_append]
      exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ he))))
    -- the edge `x x^+` lies on `P`
    have hedge : s(cyc x, cyc (cSucc x)) ∈ P.edges := by
      by_cases hlt : pos a x < pos a y
      · by_cases hge : pos a (cSucc l) ≤ pos a x
        · have he := sym2_cyc_edge_mem_cycSegWalk_reverse_of_lt hc
            (u := cSucc l) (v := y) (t := x) (by
              have e1 := fdist_eq_sub_of_pos_le a (cSucc l) x hge
              have e2 := fdist_eq_sub_of_pos_le a (cSucc l) y (le_of_lt hl_pos2)
              omega)
          exact hedge3 (by simpa [hP3def] using he)
        · have hpxl : pos a x < pos a l := by
            by_contra hnot
            push_neg at hnot
            have hEq : pos a x = pos a l := by omega
            exact hxl (pos_injective a hEq)
          have he := sym2_cyc_edge_mem_cycSegWalk_reverse_of_lt hc
            (u := cPred b) (v := l) (t := x) (by
              have e1 := fdist_eq_sub_of_pos_le a (cPred b) x (by
                rw [hpos_pb]; omega)
              have e2 := fdist_eq_sub_of_pos_le a (cPred b) l (by
                rw [hpos_pb]; omega)
              omega)
          exact hedge1 (by simpa [hP1def] using he)
      · have hgt : pos a y < pos a x := by
          by_contra hnot
          push_neg at hnot
          have hEq : pos a x = pos a y := by omega
          exact hxy (pos_injective a hEq)
        have he := sym2_cyc_edge_mem_cycSegWalk_of_lt hc
          (u := cSucc y) (v := a) (t := x) (by
            have e1 := fdist_eq_sub_of_pos_le a (cSucc y) x (by
              rw [hpos_succ_y]; omega)
            have e2 := fdist_eq_wrap_of_pos_gt a (cSucc y) a (by
              rw [pos_self, hpos_succ_y]; omega)
            have hltL := pos_lt a (cSucc y)
            have hltx := pos_lt a x
            have hle : pos a (cSucc y) ≤ pos a x := by
              rw [hpos_succ_y]
              omega
            rw [e1, e2, hpos_aa]
            omega)
        exact hedge5 (by simpa [hP5def] using he)
    -- every vertex of `P` lies in some piece
    have hPmem : ∀ {z : V}, z ∈ P.support →
        z ∈ P1.support ∨ z ∈ P2.support ∨ z ∈ P3.support ∨
        z ∈ P4.support ∨ z ∈ P5.support := by
      intro z hz
      rw [hPeq, Walk.support_append, List.mem_append] at hz
      rcases hz with h | h
      · exact Or.inl h
      · have h2 := List.mem_of_mem_tail h
        rw [Walk.support_append, List.mem_append] at h2
        rcases h2 with h | h
        · exact Or.inr (Or.inl h)
        · have h3 := List.mem_of_mem_tail h
          rw [Walk.support_append, List.mem_append] at h3
          rcases h3 with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · have h4 := List.mem_of_mem_tail h
            rw [Walk.support_append, List.mem_append] at h4
            rcases h4 with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · have h5 := List.mem_of_mem_tail h
              rw [Walk.support_append, List.mem_append] at h5
              rcases h5 with h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
              · simp [Walk.support_nil] at h
    -- cycle vertices on the segment pieces
    have hP1suppC : ∀ z ∈ P1.support, Cmem cyc z := by
      intro z hz
      have hcons := Walk.cons_tail_support P1
      rw [← hcons] at hz
      rcases List.mem_cons.mp hz with h | h
      · exact ⟨l, h.symm⟩
      · exact hP1C z h
    have hP3suppC : ∀ z ∈ P3.support, Cmem cyc z := by
      intro z hz
      have hcons := Walk.cons_tail_support P3
      rw [← hcons] at hz
      rcases List.mem_cons.mp hz with h | h
      · exact ⟨y, h.symm⟩
      · exact hP3C z h
    have hP5suppC : ∀ z ∈ P5.support, Cmem cyc z := by
      intro z hz
      have hcons := Walk.cons_tail_support P5
      rw [← hcons] at hz
      rcases List.mem_cons.mp hz with h | h
      · exact ⟨cSucc y, h.symm⟩
      · exact hP5C z h
    -- the closing argument, for either orientation of the edge on `P`
    have close_of_idx : ∀ {u v : Fin L}
        (Bu : Arc G cyc H (cyc (cSucc a)) (cyc u))
        (Bv : Arc G cyc H (cyc (cSucc a)) (cyc v))
        (huP : cyc u ∈ P.support) (hvP : cyc v ∈ P.support)
        (hidx : P.support.idxOf (cyc v) = P.support.idxOf (cyc u) + 1)
        (hu_pos : 3 < pos a u)
        (hshared : ∀ z : V, z ∈ Bu.p.support → z ∈ Bv.p.support →
          z = cyc (cSucc a)), False := by
      intro u v Bu Bv huP hvP hidx hu_pos hshared
      set Q : G.Walk (cyc u) (cyc v) := Bu.symm.p.append Bv.p with hQdef
      have hsymm : Bu.symm.p = Bu.p.reverse := rfl
      have hQcases : ∀ {z : V}, z ∈ Q.support →
          z ∈ Bu.p.support ∨ z ∈ Bv.p.support := by
        intro z hz
        have hh : z ∈ (Bu.symm.p.append Bv.p).support := hz
        rw [Walk.support_append, List.mem_append] at hh
        rcases hh with hh | hh
        · refine Or.inl ?_
          rw [hsymm, Walk.support_reverse, List.mem_reverse] at hh
          exact hh
        · exact Or.inr (List.mem_of_mem_tail hh)
      have hQpath : Q.IsPath := by
        rw [hQdef]
        refine isPath_append_of_tail_disjoint Bu.symm.isPath Bv.isPath ?_ ?_
        · intro hmem
          rcases Bv.mem_support (List.mem_of_mem_tail hmem) with h | h | h
          · have hp := congrArg (pos a) (hcyc h)
            rw [hpos_succ_a] at hp
            omega
          · have huv : u = v := hcyc h
            subst huv
            omega
          · exact h.1 ⟨u, rfl⟩
        · rw [List.disjoint_left]
          intro z hz1 hz2
          have hzBu : z ∈ Bu.p.support := by
            have hh := List.mem_of_mem_tail hz1
            rw [hsymm, Walk.support_reverse, List.mem_reverse] at hh
            exact hh
          have hzBv : z ∈ Bv.p.support := List.mem_of_mem_tail hz2
          have heq := hshared z hzBu hzBv
          subst heq
          exact start_not_mem_tail Bv.isPath hz2
      have hQdisj : ∀ z ∈ Q.support, z ≠ cyc u → z ≠ cyc v →
          z ∉ P.support := by
        intro z hzQ hz_u hz_v hzP
        have hzC : Cmem cyc z := by
          rcases hPmem hzP with h1 | h2 | h3 | h4 | h5
          · exact hP1suppC z h1
          · rcases B''.mem_support h2 with h | h | h
            · exact ⟨cPred b, h.symm⟩
            · exact ⟨y, h.symm⟩
            · exfalso
              have hne1 : z ≠ cyc (cPred b) :=
                fun he => h.1 ⟨cPred b, he.symm⟩
              have hne2 : z ≠ cyc y := fun he => h.1 ⟨y, he.symm⟩
              have h2len := isPath_length_ge_two_of_mem_support
                B''.isPath h2 hne1 hne2
              omega
          · exact hP3suppC z h3
          · have hcons := Walk.cons_tail_support P4
            rw [← hcons] at h4
            rcases List.mem_cons.mp h4 with h | h
            · exact ⟨cSucc l, h.symm⟩
            · have hz_eq : z = cyc (cSucc y) :=
                (BJCompLemma10.mem_tail_arc_of_adj (G := G) (cyc := cyc)
                  (H := H) hadj.symm (z := z)).mp (by simpa [hP4def] using h)
              exact ⟨cSucc y, hz_eq.symm⟩
          · exact hP5suppC z h5
        rcases hQcases hzQ with hh | hh
        · rcases Bu.mem_support hh with h | h | h
          · subst h
            exact hu1_notin_P hzP
          · exact hz_u h
          · exact h.1 hzC
        · rcases Bv.mem_support hh with h | h | h
          · subst h
            exact hu1_notin_P hzP
          · exact hz_v h
          · exact h.1 hzC
      obtain ⟨P', hP'path, hPsub, hQsub, hP'sub⟩ :=
        path_replace_adj_edge P hPpath' huP hvP hidx Q hQpath hQdisj
      have hP'noH : ∀ z ∈ P'.support.tail, z ∉ H := by
        intro z hz hzH
        have hzsupp : z ∈ P'.support := List.mem_of_mem_tail hz
        rcases hP'sub z hzsupp with hzP | hzQ
        · by_cases hzl : z = cyc l
          · subst hzl
            exact hdisj _ hzH l rfl
          · have hztail : z ∈ P.support.tail := by
              have hcons := Walk.cons_tail_support P
              rw [← hcons] at hzP
              exact (List.mem_cons.mp hzP).resolve_left hzl
            exact hPnoH z hztail hzH
        · rcases hQcases hzQ with hh | hh
          · rcases Bu.mem_support hh with h | h | h
            · subst h
              exact hdisj _ hzH (cSucc a) rfl
            · subst h
              exact hdisj _ hzH u rfl
            · exact h.2 hzH
          · rcases Bv.mem_support hh with h | h | h
            · subst h
              exact hdisj _ hzH (cSucc a) rfl
            · subst h
              exact hdisj _ hzH v rfl
            · exact h.2 hzH
      have hdisjP'W : P'.support.tail.Disjoint W.p.support.tail := by
        rw [List.disjoint_left]
        intro z hzP' hzW
        have hzWmem : z ∈ W.p.support := List.mem_of_mem_tail hzW
        by_cases hza : z = cyc a
        · exact start_not_mem_tail W.isPath (hza ▸ hzW)
        by_cases hzl : z = cyc l
        · subst hzl
          exact start_not_mem_tail hP'path hzP'
        · exact hP'noH z hzP' (W.interior_H z hzWmem hza hzl)
      have hu1Q : cyc (cSucc a) ∈ Q.support := by
        have hh : cyc (cSucc a) ∈ Bu.symm.p.support :=
          Walk.end_mem_support Bu.symm.p
        rw [hQdef, Walk.support_append]
        exact List.mem_append_left _ hh
      have hP'len : P.length + 1 ≤ P'.length := by
        have hsub : P.support.toFinset ⊆ P'.support.toFinset := by
          intro z hz
          simp only [List.mem_toFinset] at hz ⊢
          exact hPsub z hz
        have hstrict : P.support.toFinset ⊂ P'.support.toFinset := by
          refine ⟨hsub, ?_⟩
          intro hsup
          have hu1mem : cyc (cSucc a) ∈ P'.support.toFinset := by
            simp only [List.mem_toFinset]
            exact hQsub _ hu1Q
          have hmem := hsup hu1mem
          simp only [List.mem_toFinset] at hmem
          exact hu1_notin_P hmem
        have hcard := Finset.card_lt_card hstrict
        have hcardP : P.support.toFinset.card = P.support.length := by
          rw [List.card_toFinset,
            List.dedup_eq_self.mpr hPpath'.support_nodup]
        have hcardP' : P'.support.toFinset.card = P'.support.length := by
          rw [List.card_toFinset,
            List.dedup_eq_self.mpr hP'path.support_nodup]
        rw [hcardP, hcardP', Walk.length_support, Walk.length_support] at hcard
        omega
      have hCycle' : (P'.append W.p).IsCycle :=
        hP'path.isCycle_append W.isPath hdisjP'W (Or.inl (by omega))
      exact false_of_cycleWalk_gt hmax hCycle' (by
        rw [Walk.length_append]
        omega)
    have hne_xx : cyc x ≠ cyc (cSucc x) :=
      fun h => cSucc_ne_self hL x (hcyc h.symm)
    rcases idx_eq_succ_or_of_edge_mem P hPpath' hxP hx'P hne_xx hedge with
      hidx | hidx
    · exact close_of_idx Bx Bx' hxP hx'P hidx hx_pos
        (arc_support_inter hmax Bx Bx')
    · exact close_of_idx Bx' Bx hx'P hxP hidx (by
        rw [hpos_succ_x]
        omega) (fun z hz1 hz2 => arc_support_inter hmax Bx Bx' z hz2 hz1)

/-- **Adjacency step for Lemma 12:** given the `w_1`-arc `B''` to `y` (with
`y ∉ U ∪ W` and `y^+ ∉ U`), the successor `y^+` is adjacent to some `u_l` with
`u_l` on the open arc `C(w_1, y)`, by Lemma 2(3). -/
theorem exists_adj_succ_y_w1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfdist3 : fdist a b = 3)
    (hy_pos : 3 < pos a y)
    (B'' : Arc G cyc H (cyc (cPred b)) (cyc y))
    (hyU_succ : cyc (cSucc y) ∉ USucc G cyc H)
    (hyU : cyc y ∉ USucc G cyc H) (hyW : cyc y ∉ WPred G cyc H) :
    ∃ l : Fin L, AttIdx G cyc H l ∧ 3 < pos a (cSucc l) ∧
      pos a (cSucc l) < pos a y ∧ G.Adj (cyc (cSucc y)) (cyc (cSucc l)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have ha_att : AttIdx G cyc H a := hnext.att_a
  have hpos_b : pos a b = 3 := hfdist3
  have hpos_pb : pos a (cPred b) = 2 := by
    have h := pos_cPred_of_ne (base := a) (a := b) hnext.ne
    omega
  have hpos_succ_y : pos a (cSucc y) = pos a y + 1 := by
    have hcy_ne_a : cSucc y ≠ a := by
      intro hEq
      have hy_eq : y = cPred a := by
        have h := congrArg cPred hEq
        simpa [cPred_cSucc] using h
      apply hyW
      rw [hy_eq]
      exact mem_WPred.mpr ⟨a, ha_att, rfl⟩
    exact pos_cSucc_of_ne (base := a) (a := y) hcy_ne_a
  obtain ⟨h0, hh0H, _⟩ := hnext.att_b
  have h0_notin : h0 ∉ USucc G cyc H := by
    intro hm
    rw [mem_USucc] at hm
    obtain ⟨i, _, hEq⟩ := hm
    exact hdisj h0 hh0H (cSucc i) hEq.symm
  have hxS : cyc (cSucc y) ∉ insert h0 (USucc G cyc H) := by
    intro hm
    rw [Finset.mem_insert] at hm
    rcases hm with h1 | h1
    · exact hdisj h0 hh0H (cSucc y) h1.symm
    · exact hyU_succ h1
  have hcardS : (insert h0 (USucc G cyc H)).card =
      (AttSet G cyc H).card + 1 := by
    rw [Finset.card_insert_of_notMem h0_notin, card_USucc_eq_AttSet hcyc]
  obtain ⟨z, hzS, hadj⟩ := exists_adj_of_alphaLe_of_notMem_of_indep halpha
    (comp_S1_indep hmax hconn hdisj hh0H) hcardS hxS
  rw [Finset.mem_insert] at hzS
  rcases hzS with hz_eq | hzU
  · rw [hz_eq] at hadj
    have hAtt : AttIdx G cyc H (cSucc y) := ⟨h0, hh0H, hadj⟩
    have hne : b ≠ cSucc y := by
      intro hEq
      have hp := congrArg (pos a) hEq
      rw [hpos_b, hpos_succ_y] at hp
      omega
    have B''2 : Arc G cyc H (cyc (cPred b)) (cyc (cPred (cSucc y))) := by
      rw [cPred_cSucc]
      exact B''
    exact (no_arc_WPred_distinct hmax hconn hdisj hne hnext.att_b hAtt
      B''2).elim
  · rw [mem_USucc] at hzU
    obtain ⟨l, hl_att, hl_eq⟩ := hzU
    rw [← hl_eq] at hadj
    have hpos_succ_l : pos a (cSucc l) = pos a l + 1 :=
      (pos_cSucc_att hmax hconn hdisj ha_att hl_att).1
    have hpos_succ_a : pos a (cSucc a) = 1 := pos_cSucc_self hL a
    have hl_ne_cpredb : l ≠ cPred b := by
      intro hEq
      subst hEq
      exact false_of_att_consec hmax hconn hdisj hl_att (by
        rw [cSucc_cPred]
        exact hnext.att_b)
    have hne3 : pos a (cSucc l) ≠ 3 := by
      intro hpos3
      have hpos_l2 : pos a l = 2 := by omega
      exact hl_ne_cpredb (pos_injective a (by rw [hpos_pb]; exact hpos_l2))
    have h_i1j1 : cPred b ≠ y := by
      intro hEq
      have hp := congrArg (pos a) hEq
      rw [hpos_pb] at hp
      omega
    have h_j1i2 : cPred b ≠ cSucc y := by
      intro hEq
      have hp := congrArg (pos a) hEq
      rw [hpos_pb, hpos_succ_y] at hp
      omega
    have h_i1j2 : cSucc l ≠ y := by
      intro hEq
      apply hyU
      rw [← hEq]
      exact mem_USucc.mpr ⟨l, hl_att, rfl⟩
    have h_j2i2 : cSucc l ≠ cSucc y := by
      intro hEq
      have hly : l = y := cSucc_injective hEq
      subst hly
      exact absurd hadj G.irrefl
    have h_j12 : cPred b ≠ cSucc l := by
      intro hEq
      have hp := congrArg (pos a) hEq
      rw [hpos_pb, hpos_succ_l] at hp
      have hpos_l1 : pos a l = 1 := by omega
      have hl_eq2 : l = cSucc a :=
        pos_injective a (by rw [hpos_succ_a]; exact hpos_l1)
      subst hl_eq2
      exact false_of_att_consec hmax hconn hdisj ha_att hl_att
    have hOn2 : OnOpen (cPred b) y (cSucc l) :=
      lemma2_WU hmax hconn hdisj rfl ⟨b, hnext.att_b, rfl⟩
        ⟨l, hl_att, rfl⟩ h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12
        B''.symm (Arc.of_adj hadj)
    have hne2' : pos a (cSucc l) ≠ 2 := by
      intro h2
      apply h_j12
      apply pos_injective a
      rw [hpos_pb]
      exact h2.symm
    have hfd2 : fdist (cPred b) y = pos a y - 2 := by
      have hh := pos_eq_add_fdist_of_le (base := a) (s := cPred b) (t := y) (by
        rw [hpos_pb]; omega)
      omega
    have hge2 : 2 ≤ pos a (cSucc l) := by
      by_contra hnot
      push_neg at hnot
      have hfdw := fdist_eq_wrap_of_pos_gt a (cPred b) (cSucc l) (by
        rw [hpos_pb]; omega)
      have h2 := hOn2.2
      have hltL := pos_lt a (cSucc l)
      have hlty := pos_lt a y
      omega
    have hfd1 : fdist (cPred b) (cSucc l) = pos a (cSucc l) - 2 := by
      have hh := pos_eq_add_fdist_of_le (base := a) (s := cPred b)
        (t := cSucc l) (by rw [hpos_pb]; omega)
      omega
    have h2 := hOn2.2
    rw [hfd1, hfd2] at h2
    exact ⟨l, hl_att, by omega, by omega, hadj⟩

end ProofGen.Conjecture199.BJCompLemma12Core
