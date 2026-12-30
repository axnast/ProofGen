import ProofGen.Conjecture199.Conjecture199BJCompLemma10
import ProofGen.Conjecture199.Conjecture199BJCompSegLen
import ProofGen.Conjecture199.Conjecture199BJCompFinalDichotomy

/-!
# WOWII Conjecture 199 - final Satz 3 path assembly (Module #69)

Constructs the two explicit paths `P'` appearing in the final Satz 3 argument
(pp. 208-209):

* **Case `(alpha)`** (two joined vertices of `P^*`): with the branch vertex
  labelled `v_1`, the path runs from `v_1` to `v_{j+1}` and uses
  `C^-[v_1, p_i]`, the edge `p_i p_1`, `C[p_1, w_j]`, the edge `w_j u_i`,
  and `C^-[u_i, v_{j+1}]`.
* **Case `(beta)`** (an edge between `P^*` and `U \ U^*`): the path runs from
  `v_1` to `v_i` and uses `C^-[v_1, u_i]`, the edge `u_i p_1`, and
  `C[p_1, v_i]`.

In both cases the path is simple, has length `L - 2`, lies entirely on the
cycle, and contains every cycle vertex except `u_1 = cyc (cSucc a_1)`.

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

namespace ProofGen.Conjecture199.BJCompFinalPath

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma10
open ProofGen.Conjecture199.BJCompSegLen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Support decomposition for left-associated five-piece paths -/

lemma mem_support_append5 {G : SimpleGraph V} {a b c d e f : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d)
    (w4 : G.Walk d e) (w5 : G.Walk e f) {z : V} :
    z ∈ ((((w1.append w2).append w3).append w4).append w5).support ↔
      z ∈ w1.support ∨ z ∈ w2.support.tail ∨ z ∈ w3.support.tail ∨
        z ∈ w4.support.tail ∨ z ∈ w5.support.tail := by
  simp only [Walk.support_append, List.mem_append]
  tauto

lemma mem_support_append3 {G : SimpleGraph V} {a b c d : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d) {z : V} :
    z ∈ ((w1.append w2).append w3).support ↔
      z ∈ w1.support ∨ z ∈ w2.support.tail ∨ z ∈ w3.support.tail := by
  simp only [Walk.support_append, List.mem_append]
  tauto

lemma mem_reverse_support {G : SimpleGraph V} {x y : V} (w : G.Walk x y) {z : V} :
    z ∈ w.reverse.support ↔ z ∈ w.support := by
  simp only [Walk.support_reverse, List.mem_reverse]

lemma pos_p1_eq {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) (a : Fin L) :
    pos a (cSucc (cSucc a)) = 2 := by
  have hL : 2 < L := by have := hmax.1.1; omega
  exact fdist_two_succ hL a

lemma pos_u1_eq {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) (a : Fin L) :
    pos a (cSucc a) = 1 :=
  pos_cSucc_self hmax.1.1 a

/-! ## Case `(alpha)` path -/

/-- The five-piece path `P'` in final case `(alpha)`. -/
noncomputable def alphaPath {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hc : IsCycleEmb G L cyc) {a1 ai b0 : Fin L}
    (hpip1 : G.Adj (cyc (cSucc (cSucc ai))) (cyc (cSucc (cSucc a1))))
    (hwui : G.Adj (cyc (cPred b0)) (cyc (cSucc ai))) :
    G.Walk (cyc a1) (cyc b0) :=
  let W1 : G.Walk (cyc a1) (cyc (cSucc (cSucc ai))) :=
    (cycSegWalk hc (cSucc (cSucc ai)) a1).reverse
  let W2 : G.Walk (cyc (cSucc (cSucc ai))) (cyc (cSucc (cSucc a1))) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hpip1).p
  let W3 : G.Walk (cyc (cSucc (cSucc a1))) (cyc (cPred b0)) :=
    cycSegWalk hc (cSucc (cSucc a1)) (cPred b0)
  let W4 : G.Walk (cyc (cPred b0)) (cyc (cSucc ai)) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hwui).p
  let W5 : G.Walk (cyc (cSucc ai)) (cyc b0) :=
    (cycSegWalk hc b0 (cSucc ai)).reverse
  ((((W1.append W2).append W3).append W4).append W5)

theorem alphaPath_isPath {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc) {a1 ai b0 : Fin L}
    (hpip1 : G.Adj (cyc (cSucc (cSucc ai))) (cyc (cSucc (cSucc a1))))
    (hwui : G.Adj (cyc (cPred b0)) (cyc (cSucc ai)))
    (hp1_lt_w0 : pos a1 (cSucc (cSucc a1)) < pos a1 (cPred b0))
    (hw0_lt_b0 : pos a1 (cPred b0) < pos a1 b0)
    (hb0_le_ui : pos a1 b0 ≤ pos a1 (cSucc ai))
    (hui_lt_pi : pos a1 (cSucc ai) < pos a1 (cSucc (cSucc ai))) :
    (alphaPath (H := H) hmax.1 hpip1 hwui).IsPath := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  set W1 : G.Walk (cyc a1) (cyc (cSucc (cSucc ai))) :=
    (cycSegWalk hc (cSucc (cSucc ai)) a1).reverse with hW1
  set W2 : G.Walk (cyc (cSucc (cSucc ai))) (cyc (cSucc (cSucc a1))) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hpip1).p with hW2
  set W3 : G.Walk (cyc (cSucc (cSucc a1))) (cyc (cPred b0)) :=
    cycSegWalk hc (cSucc (cSucc a1)) (cPred b0) with hW3
  set W4 : G.Walk (cyc (cPred b0)) (cyc (cSucc ai)) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hwui).p with hW4
  set W5 : G.Walk (cyc (cSucc ai)) (cyc b0) :=
    (cycSegWalk hc b0 (cSucc ai)).reverse with hW5
  have hp1pos : pos a1 (cSucc (cSucc a1)) = 2 := pos_p1_eq hmax a1
  have h1 : ∀ t, cyc t ∈ W1.support.tail ↔
      pos a1 (cSucc (cSucc ai)) ≤ pos a1 t := by
    intro t
    have hcond : pos a1 a1 < pos a1 (cSucc (cSucc ai)) := by
      rw [pos_self]
      have := pos_lt a1 (cSucc ai)
      omega
    have hstep := mem_cycSegWalk_reverse_tail_pos_of_gt (cyc := cyc) hc
      (base := a1) (u := cSucc (cSucc ai)) (v := a1) (t := t) hcond
    have h' : cyc t ∈ W1.support.tail ↔
        pos a1 (cSucc (cSucc ai)) ≤ pos a1 t ∨ pos a1 t < pos a1 a1 := by
      simpa [W1] using hstep
    simpa only [pos_self, Nat.not_lt_zero, or_false] using h'
  have h2 : ∀ t, cyc t ∈ W2.support.tail ↔ pos a1 t = 2 := by
    intro t
    have hmem : cyc t ∈ W2.support.tail ↔ cyc t = cyc (cSucc (cSucc a1)) := by
      simpa [W2] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hpip1 (z := cyc t))
    rw [hmem]
    constructor
    · intro heq
      have hEq : t = cSucc (cSucc a1) := hcyc heq
      rw [hEq, hp1pos]
    · intro hpos
      apply congrArg cyc
      apply pos_injective a1
      rw [hp1pos]
      exact hpos
  have h3 : ∀ t, cyc t ∈ W3.support.tail ↔
      2 < pos a1 t ∧ pos a1 t ≤ pos a1 (cPred b0) := by
    intro t
    have hle : pos a1 (cSucc (cSucc a1)) ≤ pos a1 (cPred b0) :=
      le_of_lt hp1_lt_w0
    have h' := mem_cycSegWalk_tail_pos_of_le (cyc := cyc) hc
      (base := a1) (u := cSucc (cSucc a1)) (v := cPred b0) (t := t) hle
    have h'' : cyc t ∈ W3.support.tail ↔
        pos a1 (cSucc (cSucc a1)) < pos a1 t ∧ pos a1 t ≤ pos a1 (cPred b0) := by
      simpa [W3] using h'
    rw [h'', hp1pos]
  have h4 : ∀ t, cyc t ∈ W4.support.tail ↔ pos a1 t = pos a1 (cSucc ai) := by
    intro t
    have hmem : cyc t ∈ W4.support.tail ↔ cyc t = cyc (cSucc ai) := by
      simpa [W4] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hwui (z := cyc t))
    rw [hmem]
    constructor
    · intro heq
      have hEq : t = cSucc ai := hcyc heq
      rw [hEq]
    · intro hpos
      apply congrArg cyc
      exact pos_injective a1 hpos
  have h5 : ∀ t, cyc t ∈ W5.support.tail ↔
      pos a1 b0 ≤ pos a1 t ∧ pos a1 t < pos a1 (cSucc ai) := by
    intro t
    have h' := mem_cycSegWalk_reverse_tail_pos_of_le (cyc := cyc) hc
      (base := a1) (u := b0) (v := cSucc ai) (t := t) hb0_le_ui
    simpa [W5] using h'
  have hW1p : W1.IsPath := (cycSegWalk_isPath hc _ _).reverse
  have hW2p : W2.IsPath := (Arc.of_adj (G := G) (cyc := cyc) (H := H) hpip1).isPath
  have hW3p : W3.IsPath := cycSegWalk_isPath hc _ _
  have hW4p : W4.IsPath := (Arc.of_adj (G := G) (cyc := cyc) (H := H) hwui).isPath
  have hW5p : W5.IsPath := (cycSegWalk_isPath hc _ _).reverse
  -- start non-membership in later tails
  have h0_2 : cyc a1 ∉ W2.support.tail := by
    intro hm
    have := (h2 a1).mp hm
    rw [pos_self] at this
    omega
  have h0_3 : cyc a1 ∉ W3.support.tail := by
    intro hm
    have := (h3 a1).mp hm
    rw [pos_self] at this
    omega
  have h0_4 : cyc a1 ∉ W4.support.tail := by
    intro hm
    have h := (h4 a1).mp hm
    rw [pos_self] at h
    omega
  have h0_5 : cyc a1 ∉ W5.support.tail := by
    intro hm
    have := (h5 a1).mp hm
    rw [pos_self] at this
    omega
  -- pairwise tail disjointness
  have hd12 : W1.support.tail.Disjoint W2.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    -- z is cycle vertex because it is in tails of cycle walks/edge
    by_cases hzC : ∃ t, cyc t = z
    · obtain ⟨t, rfl⟩ := hzC
      have a1 := (h1 t).mp hz1
      have a2 := (h2 t).mp hz2
      omega
    · -- impossible: W2 tail element is cyc p1
      have hz2' : z = cyc (cSucc (cSucc a1)) := by
        simpa [W2] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hpip1 (z := z)).mp hz2
      exact hzC ⟨cSucc (cSucc a1), hz2'.symm⟩
  have hd13 : W1.support.tail.Disjoint W3.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz3
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc _ _ (by simpa [W3] using hz3)
    have a1 := (h1 t).mp hz1
    have a3 := (h3 t).mp hz3
    omega
  have hd14 : W1.support.tail.Disjoint W4.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz4
    have hz4' : z = cyc (cSucc ai) := by
      simpa [W4] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hwui (z := z)).mp hz4
    subst z
    have a1 := (h1 (cSucc ai)).mp hz1
    omega
  have hd15 : W1.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz5
    obtain ⟨t, rfl⟩ := cycSegWalk_reverse_tail_mem_Cmem hc _ _ (by simpa [W5] using hz5)
    have a1 := (h1 t).mp hz1
    have a5 := (h5 t).mp hz5
    omega
  have hd23 : W2.support.tail.Disjoint W3.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz3
    have hz2' : z = cyc (cSucc (cSucc a1)) := by
      simpa [W2] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hpip1 (z := z)).mp hz2
    subst z
    have a3 := (h3 (cSucc (cSucc a1))).mp hz3
    rw [hp1pos] at a3
    omega
  have hd24 : W2.support.tail.Disjoint W4.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz4
    have hz2' : z = cyc (cSucc (cSucc a1)) := by
      simpa [W2] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hpip1 (z := z)).mp hz2
    have hz4' : z = cyc (cSucc ai) := by
      simpa [W4] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hwui (z := z)).mp hz4
    rw [hz2'] at hz4'
    have hEq := hcyc hz4'.symm
    have hp := congrArg (pos a1) hEq
    rw [hp1pos] at hp
    -- pos u_i > pos w0 > pos p1 = 2
    have hw0pos : pos a1 (cPred b0) < L := pos_lt a1 _
    omega
  have hd25 : W2.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz5
    have hz2' : z = cyc (cSucc (cSucc a1)) := by
      simpa [W2] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hpip1 (z := z)).mp hz2
    subst z
    have a5 := (h5 (cSucc (cSucc a1))).mp hz5
    rw [hp1pos] at a5
    omega
  have hd34 : W3.support.tail.Disjoint W4.support.tail := by
    rw [List.disjoint_left]
    intro z hz3 hz4
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc _ _ (by simpa [W3] using hz3)
    have a3 := (h3 t).mp hz3
    have a4 := (h4 t).mp hz4
    omega
  have hd35 : W3.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz3 hz5
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc _ _ (by simpa [W3] using hz3)
    have a3 := (h3 t).mp hz3
    have a5 := (h5 t).mp hz5
    omega
  have hd45 : W4.support.tail.Disjoint W5.support.tail := by
    rw [List.disjoint_left]
    intro z hz4 hz5
    have hz4' : z = cyc (cSucc ai) := by
      simpa [W4] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hwui (z := z)).mp hz4
    rw [hz4'] at hz5
    have a5 := (h5 (cSucc ai)).mp hz5
    omega
  have h := isPath_append5 (w1 := W1) (w2 := W2) (w3 := W3) (w4 := W4) (w5 := W5)
    hW1p hW2p hW3p hW4p hW5p
    h0_2 h0_3 h0_4 h0_5 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45
  simpa only [alphaPath, hW1, hW2, hW3, hW4, hW5] using h

theorem alphaPath_length {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc) {a1 ai b0 : Fin L}
    (hpip1 : G.Adj (cyc (cSucc (cSucc ai))) (cyc (cSucc (cSucc a1))))
    (hwui : G.Adj (cyc (cPred b0)) (cyc (cSucc ai)))
    (hp1_lt_w0 : pos a1 (cSucc (cSucc a1)) < pos a1 (cPred b0))
    (hw0_lt_b0 : pos a1 (cPred b0) < pos a1 b0)
    (hb0_le_ui : pos a1 b0 ≤ pos a1 (cSucc ai))
    (hui_lt_pi : pos a1 (cSucc ai) < pos a1 (cSucc (cSucc ai))) :
    (alphaPath (H := H) hmax.1 hpip1 hwui).length = L - 2 := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  set u1i : Fin L := cSucc a1 with hu1i
  set p1i : Fin L := @cSucc L (cSucc a1) with hp1i
  set ui : Fin L := cSucc ai with hui_def
  set pi : Fin L := cSucc (cSucc ai) with hpi_def
  set w0 : Fin L := cPred b0 with hw0_def
  set W1 : G.Walk (cyc a1) (cyc pi) := (cycSegWalk hc pi a1).reverse with hW1
  set W2 : G.Walk (cyc pi) (cyc p1i) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hpip1).p with hW2
  set W3 : G.Walk (cyc p1i) (cyc w0) := cycSegWalk hc p1i w0 with hW3
  set W4 : G.Walk (cyc w0) (cyc ui) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hwui).p with hW4
  set W5 : G.Walk (cyc ui) (cyc b0) := (cycSegWalk hc b0 ui).reverse with hW5
  have hp1pos : pos a1 p1i = 2 := pos_p1_eq hmax a1
  have hpi_eq : pos a1 pi = pos a1 ui + 1 := by
    have hne : cSucc ui ≠ a1 := by
      intro hEq
      have h0 : pos a1 pi = 0 := by
        change pos a1 (cSucc ui) = 0
        rw [hEq, pos_self]
      omega
    exact pos_cSucc_of_ne hne
  have hb0_eq : pos a1 b0 = pos a1 w0 + 1 := by
    have hne : cSucc w0 ≠ a1 := by
      intro hEq
      have h0 : pos a1 b0 = 0 := by
        have h' : cSucc w0 = b0 := cSucc_cPred b0
        rw [← h', hEq, pos_self]
      omega
    have h := pos_cSucc_of_ne (base := a1) (a := w0) hne
    have h' : cSucc w0 = b0 := cSucc_cPred b0
    simpa only [h'] using h
  have hlen1 : W1.length = L - pos a1 pi := by
    have hcond : pos a1 a1 < pos a1 pi := by
      rw [pos_self]
      have := pos_lt a1 ui
      omega
    rw [Walk.length_reverse]
    have h := cycSegWalk_length_eq_pos_wrap (cyc := cyc) hc
      (base := a1) (u := pi) (v := a1) hcond
    simpa [W1, pos_self] using h
  have hlen2 : W2.length = 1 := by
    simp [W2, Arc.of_adj]
  have hlen3 : W3.length = pos a1 w0 - pos a1 p1i := by
    have hle : pos a1 p1i ≤ pos a1 w0 := le_of_lt hp1_lt_w0
    simpa [W3] using cycSegWalk_length_eq_pos_sub (cyc := cyc) hc
      (base := a1) (u := p1i) (v := w0) hle
  have hlen4 : W4.length = 1 := by
    simp [W4, Arc.of_adj]
  have hlen5 : W5.length = pos a1 ui - pos a1 b0 := by
    have h := cycSegWalk_length_eq_pos_sub (cyc := cyc) hc
      (base := a1) (u := b0) (v := ui) hb0_le_ui
    simpa [W5, Walk.length_reverse] using h
  have hw0L : pos a1 w0 < L := pos_lt a1 w0
  have hb0L : pos a1 b0 < L := pos_lt a1 b0
  have huiL : pos a1 ui < L := pos_lt a1 ui
  have hpiL : pos a1 pi < L := pos_lt a1 pi
  have hmain : ((((W1.append W2).append W3).append W4).append W5).length = L - 2 := by
    simp only [Walk.length_append]
    omega
  simpa only [alphaPath, hW1, hW2, hW3, hW4, hW5] using hmain

theorem alphaPath_support_mem_Cmem {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc) {a1 ai b0 : Fin L}
    (hpip1 : G.Adj (cyc (cSucc (cSucc ai))) (cyc (cSucc (cSucc a1))))
    (hwui : G.Adj (cyc (cPred b0)) (cyc (cSucc ai))) {z : V}
    (hz : z ∈ (alphaPath (H := H) hmax.1 hpip1 hwui).support) :
    Cmem cyc z := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  set W1 : G.Walk (cyc a1) (cyc (cSucc (cSucc ai))) :=
    (cycSegWalk hc (cSucc (cSucc ai)) a1).reverse with hW1
  set W2 : G.Walk (cyc (cSucc (cSucc ai))) (cyc (cSucc (cSucc a1))) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hpip1).p with hW2
  set W3 : G.Walk (cyc (cSucc (cSucc a1))) (cyc (cPred b0)) :=
    cycSegWalk hc (cSucc (cSucc a1)) (cPred b0) with hW3
  set W4 : G.Walk (cyc (cPred b0)) (cyc (cSucc ai)) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hwui).p with hW4
  set W5 : G.Walk (cyc (cSucc ai)) (cyc b0) :=
    (cycSegWalk hc b0 (cSucc ai)).reverse with hW5
  have hz' : z ∈ ((((W1.append W2).append W3).append W4).append W5).support := by
    simpa only [alphaPath, hW1, hW2, hW3, hW4, hW5] using hz
  rw [mem_support_append5] at hz'
  rcases hz' with h | h | h | h | h
  · have hmem : z ∈ (cycSegWalk hc (cSucc (cSucc ai)) a1).support := by
      have := (mem_reverse_support (x := cyc (cSucc (cSucc ai)))
        (y := cyc a1) (cycSegWalk hc (cSucc (cSucc ai)) a1)).mp (by simpa [W1] using h)
      exact this
    exact cycSegWalk_mem_Cmem hc _ _ hmem
  · have hz2 : z = cyc (cSucc (cSucc a1)) := by
      simpa [W2] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hpip1 (z := z)).mp h
    exact ⟨cSucc (cSucc a1), hz2.symm⟩
  · exact cycSegWalk_tail_mem_Cmem hc _ _ (by simpa [W3] using h)
  · have hz4 : z = cyc (cSucc ai) := by
      simpa [W4] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hwui (z := z)).mp h
    exact ⟨cSucc ai, hz4.symm⟩
  · exact cycSegWalk_reverse_tail_mem_Cmem hc _ _ (by simpa [W5] using h)

theorem alphaPath_not_u1_support {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc) {a1 ai b0 : Fin L}
    (hpip1 : G.Adj (cyc (cSucc (cSucc ai))) (cyc (cSucc (cSucc a1))))
    (hwui : G.Adj (cyc (cPred b0)) (cyc (cSucc ai)))
    (hp1_lt_w0 : pos a1 (cSucc (cSucc a1)) < pos a1 (cPred b0))
    (hw0_lt_b0 : pos a1 (cPred b0) < pos a1 b0)
    (hb0_le_ui : pos a1 b0 ≤ pos a1 (cSucc ai))
    (hui_lt_pi : pos a1 (cSucc ai) < pos a1 (cSucc (cSucc ai))) :
    cyc (cSucc a1) ∉ (alphaPath (H := H) hmax.1 hpip1 hwui).support := by
  classical
  intro hmem
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  set ui : Fin L := cSucc ai with hui_def
  set pi : Fin L := cSucc (cSucc ai) with hpi_def
  set p1i : Fin L := cSucc (cSucc a1) with hp1i_def
  set w0 : Fin L := cPred b0 with hw0_def
  set u1i : Fin L := cSucc a1 with hu1i_def
  set W1 : G.Walk (cyc a1) (cyc pi) := (cycSegWalk hc pi a1).reverse with hW1
  set W2 : G.Walk (cyc pi) (cyc p1i) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hpip1).p with hW2
  set W3 : G.Walk (cyc p1i) (cyc w0) := cycSegWalk hc p1i w0 with hW3
  set W4 : G.Walk (cyc w0) (cyc ui) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) hwui).p with hW4
  set W5 : G.Walk (cyc ui) (cyc b0) := (cycSegWalk hc b0 ui).reverse with hW5
  have hmem' : cyc u1i ∈ ((((W1.append W2).append W3).append W4).append W5).support := by
    simpa only [alphaPath, hW1, hW2, hW3, hW4, hW5, hu1i_def] using hmem
  rw [mem_support_append5] at hmem'
  have hp1pos : pos a1 p1i = 2 := pos_p1_eq hmax a1
  have hu1pos : pos a1 u1i = 1 := pos_u1_eq hmax a1
  have hui_gt : 2 < pos a1 ui := by
    have h1 := hp1_lt_w0
    have h2 := hw0_lt_b0
    omega
  have hpi_gt : pos a1 ui < pos a1 pi := hui_lt_pi
  rcases hmem' with h | h | h | h | h
  · -- in W1 support: forward segment from pi to a1
    have hrev : cyc u1i ∈ (cycSegWalk hc pi a1).support := by
      have := (mem_reverse_support (x := cyc pi) (y := cyc a1)
        (cycSegWalk hc pi a1)).mp (by simpa [W1] using h)
      exact this
    have hfd := (mem_cycSegWalk_iff (cyc := cyc) hc (i := pi) (j := a1) (t := u1i)).mp hrev
    have hgt : pos a1 u1i < pos a1 pi := by omega
    have h1 : fdist pi u1i = L - pos a1 pi + pos a1 u1i :=
      fdist_eq_wrap_of_pos_gt a1 pi u1i hgt
    have h2 : fdist pi a1 = L - pos a1 pi := by
      have hg : pos a1 a1 < pos a1 pi := by
        rw [pos_self]
        have := pos_lt a1 ui
        omega
      have h' := fdist_eq_wrap_of_pos_gt a1 pi a1 hg
      simpa [pos_self] using h'
    rw [h1, h2, hu1pos] at hfd
    have hpiL := pos_lt a1 pi
    omega
  · -- in W2 tail
    have h2mem : cyc u1i ∈ W2.support.tail := h
    have heq : cyc u1i = cyc p1i :=
      (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hpip1 (z := cyc u1i)).mp (by simpa [W2] using h2mem)
    have hidx : u1i = p1i := hcyc heq
    have hp := congrArg (pos a1) hidx
    omega
  · -- in W3 tail
    have hle : pos a1 p1i ≤ pos a1 w0 := le_of_lt hp1_lt_w0
    have hm := (mem_cycSegWalk_tail_pos_of_le (cyc := cyc) hc
      (base := a1) (u := p1i) (v := w0) (t := u1i) hle).mp (by simpa [W3] using h)
    omega
  · -- in W4 tail
    have heq : cyc u1i = cyc ui :=
      (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) hwui (z := cyc u1i)).mp (by simpa [W4] using h)
    have hidx : u1i = ui := hcyc heq
    have hp := congrArg (pos a1) hidx
    omega
  · -- in W5 tail
    have hm := (mem_cycSegWalk_reverse_tail_pos_of_le (cyc := cyc) hc
      (base := a1) (u := b0) (v := ui) (t := u1i) hb0_le_ui).mp (by simpa [W5] using h)
    omega

theorem alphaPath_support_eq {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc) {a1 ai b0 : Fin L}
    (hpip1 : G.Adj (cyc (cSucc (cSucc ai))) (cyc (cSucc (cSucc a1))))
    (hwui : G.Adj (cyc (cPred b0)) (cyc (cSucc ai)))
    (hp1_lt_w0 : pos a1 (cSucc (cSucc a1)) < pos a1 (cPred b0))
    (hw0_lt_b0 : pos a1 (cPred b0) < pos a1 b0)
    (hb0_le_ui : pos a1 b0 ≤ pos a1 (cSucc ai))
    (hui_lt_pi : pos a1 (cSucc ai) < pos a1 (cSucc (cSucc ai)))
    {t : Fin L} :
    cyc t ∈ (alphaPath (H := H) hmax.1 hpip1 hwui).support ↔ t ≠ cSucc a1 := by
  classical
  have hmax' := hmax
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hP := alphaPath_isPath (H := H) hmax hpip1 hwui
    hp1_lt_w0 hw0_lt_b0 hb0_le_ui hui_lt_pi
  have hlen := alphaPath_length (H := H) hmax hpip1 hwui
    hp1_lt_w0 hw0_lt_b0 hb0_le_ui hui_lt_pi
  have hnot := alphaPath_not_u1_support (H := H) hmax hpip1 hwui
    hp1_lt_w0 hw0_lt_b0 hb0_le_ui hui_lt_pi
  set P : G.Walk (cyc a1) (cyc b0) := alphaPath (H := H) hmax.1 hpip1 hwui with hPdef
  have hsupplen : P.support.length = L - 1 := by
    have h := P.length_support
    rw [hlen] at h
    omega
  have hnodup : P.support.Nodup := hP.support_nodup
  set S : Finset V := (Finset.univ.erase (cSucc a1)).image cyc with hSdef
  have hScard : S.card = L - 1 := by
    rw [hSdef, Finset.card_image_of_injective]
    · simp
    · exact hcyc
  have hsub : P.support.toFinset ⊆ S := by
    intro z hz
    rw [List.mem_toFinset] at hz
    have hzC := alphaPath_support_mem_Cmem (H := H) hmax hpip1 hwui (by simpa [hPdef] using hz)
    obtain ⟨s, hs⟩ := hzC
    rw [hSdef, Finset.mem_image]
    refine ⟨s, ?_, hs⟩
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro hs1
    apply hnot
    have hmemP : cyc s ∈ P.support := by rw [hs]; exact hz
    rw [hs1] at hmemP
    simpa [hPdef] using hmemP
  have hcardSupp : P.support.toFinset.card = L - 1 := by
    rw [List.toFinset_card_of_nodup hnodup, hsupplen]
  have heqS : P.support.toFinset = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hScard, hcardSupp])
  constructor
  · intro hmem ht
    rw [ht] at hmem
    exact hnot (by simpa [hPdef] using hmem)
  · intro ht
    have hmemS : cyc t ∈ S := by
      rw [hSdef, Finset.mem_image]
      refine ⟨t, ?_, rfl⟩
      rw [Finset.mem_erase]
      exact ⟨ht, Finset.mem_univ _⟩
    rw [← heqS, List.mem_toFinset] at hmemS
    simpa [hPdef] using hmemS

/-! ## Case `(beta)` path -/

/-- The three-piece path `P'` in final case `(beta)`. -/
noncomputable def betaPath {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hc : IsCycleEmb G L cyc) {a1 ai : Fin L}
    (huip1 : G.Adj (cyc (cSucc ai)) (cyc (cSucc (cSucc a1)))) :
    G.Walk (cyc a1) (cyc ai) :=
  let W1 : G.Walk (cyc a1) (cyc (cSucc ai)) :=
    (cycSegWalk hc (cSucc ai) a1).reverse
  let W2 : G.Walk (cyc (cSucc ai)) (cyc (cSucc (cSucc a1))) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) huip1).p
  let W3 : G.Walk (cyc (cSucc (cSucc a1))) (cyc ai) :=
    cycSegWalk hc (cSucc (cSucc a1)) ai
  (W1.append W2).append W3

theorem betaPath_isPath {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc) {a1 ai : Fin L}
    (huip1 : G.Adj (cyc (cSucc ai)) (cyc (cSucc (cSucc a1))))
    (hp1_ai : pos a1 (cSucc (cSucc a1)) < pos a1 ai)
    (hai_ui : pos a1 ai < pos a1 (cSucc ai)) :
    (betaPath (H := H) hmax.1 huip1).IsPath := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  set p1i : Fin L := cSucc (cSucc a1) with hp1i_def
  set ui : Fin L := cSucc ai with hui_def
  set W1 : G.Walk (cyc a1) (cyc ui) := (cycSegWalk hc ui a1).reverse with hW1
  set W2 : G.Walk (cyc ui) (cyc p1i) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) huip1).p with hW2
  set W3 : G.Walk (cyc p1i) (cyc ai) := cycSegWalk hc p1i ai with hW3
  have hp1pos : pos a1 p1i = 2 := pos_p1_eq hmax a1
  have h1 : ∀ t, cyc t ∈ W1.support.tail ↔ pos a1 ui ≤ pos a1 t := by
    intro t
    have hcond : pos a1 a1 < pos a1 ui := by
      rw [pos_self]
      have := pos_lt a1 ai
      omega
    have hstep := mem_cycSegWalk_reverse_tail_pos_of_gt (cyc := cyc) hc
      (base := a1) (u := ui) (v := a1) (t := t) hcond
    have h' : cyc t ∈ W1.support.tail ↔
        pos a1 ui ≤ pos a1 t ∨ pos a1 t < pos a1 a1 := by
      simpa [W1] using hstep
    simpa only [pos_self, Nat.not_lt_zero, or_false] using h'
  have h2 : ∀ t, cyc t ∈ W2.support.tail ↔ pos a1 t = 2 := by
    intro t
    have hmem : cyc t ∈ W2.support.tail ↔ cyc t = cyc p1i := by
      simpa [W2] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) huip1 (z := cyc t))
    rw [hmem]
    constructor
    · intro heq
      have hEq : t = p1i := hmax.1.2.1 heq
      rw [hEq, hp1pos]
    · intro hpos
      apply congrArg cyc
      apply pos_injective a1
      rw [hp1pos]
      exact hpos
  have h3 : ∀ t, cyc t ∈ W3.support.tail ↔
      2 < pos a1 t ∧ pos a1 t ≤ pos a1 ai := by
    intro t
    have hle : pos a1 p1i ≤ pos a1 ai := le_of_lt hp1_ai
    have h' := mem_cycSegWalk_tail_pos_of_le (cyc := cyc) hc
      (base := a1) (u := p1i) (v := ai) (t := t) hle
    have h'' : cyc t ∈ W3.support.tail ↔
        pos a1 p1i < pos a1 t ∧ pos a1 t ≤ pos a1 ai := by
      simpa [W3] using h'
    rw [h'', hp1pos]
  have hW1p : W1.IsPath := (cycSegWalk_isPath hc _ _).reverse
  have hW2p : W2.IsPath := (Arc.of_adj (G := G) (cyc := cyc) (H := H) huip1).isPath
  have hW3p : W3.IsPath := cycSegWalk_isPath hc _ _
  have h0_2 : cyc a1 ∉ W2.support.tail := by
    intro hm
    have := (h2 a1).mp hm
    rw [pos_self] at this
    omega
  have h0_3 : cyc a1 ∉ W3.support.tail := by
    intro hm
    have := (h3 a1).mp hm
    rw [pos_self] at this
    omega
  have hd12 : W1.support.tail.Disjoint W2.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have hz2' : z = cyc p1i := by
      simpa [W2] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) huip1 (z := z)).mp hz2
    subst z
    have a1m := (h1 p1i).mp hz1
    rw [hp1pos] at a1m
    omega
  have hd13 : W1.support.tail.Disjoint W3.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz3
    obtain ⟨t, rfl⟩ := cycSegWalk_tail_mem_Cmem hc _ _ (by simpa [W3] using hz3)
    have a1m := (h1 t).mp hz1
    have a3 := (h3 t).mp hz3
    omega
  have hd23 : W2.support.tail.Disjoint W3.support.tail := by
    rw [List.disjoint_left]
    intro z hz2 hz3
    have hz2' : z = cyc p1i := by
      simpa [W2] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) huip1 (z := z)).mp hz2
    subst z
    have a3 := (h3 p1i).mp hz3
    rw [hp1pos] at a3
    omega
  have h := isPath_append3 (p := W1) (q := W2) (r := W3)
    hW1p hW2p hW3p h0_2 h0_3 hd12 hd13 hd23
  simpa only [betaPath, hW1, hW2, hW3] using h

theorem betaPath_length {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc) {a1 ai : Fin L}
    (huip1 : G.Adj (cyc (cSucc ai)) (cyc (cSucc (cSucc a1))))
    (hp1_ai : pos a1 (cSucc (cSucc a1)) < pos a1 ai)
    (hai_ui : pos a1 ai < pos a1 (cSucc ai)) :
    (betaPath (H := H) hmax.1 huip1).length = L - 2 := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  set p1i : Fin L := cSucc (cSucc a1) with hp1i_def
  set ui : Fin L := cSucc ai with hui_def
  set W1 : G.Walk (cyc a1) (cyc ui) := (cycSegWalk hc ui a1).reverse with hW1
  set W2 : G.Walk (cyc ui) (cyc p1i) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) huip1).p with hW2
  set W3 : G.Walk (cyc p1i) (cyc ai) := cycSegWalk hc p1i ai with hW3
  have hp1pos : pos a1 p1i = 2 := pos_p1_eq hmax a1
  have hui_eq : pos a1 ui = pos a1 ai + 1 := by
    have hne : cSucc ai ≠ a1 := by
      intro hEq
      have h0 : pos a1 ui = 0 := by
        change pos a1 (cSucc ai) = 0
        rw [hEq, pos_self]
      omega
    exact pos_cSucc_of_ne hne
  have hlen1 : W1.length = L - pos a1 ui := by
    have hcond : pos a1 a1 < pos a1 ui := by
      rw [pos_self]
      have := pos_lt a1 ai
      omega
    rw [Walk.length_reverse]
    have h := cycSegWalk_length_eq_pos_wrap (cyc := cyc) hc
      (base := a1) (u := ui) (v := a1) hcond
    simpa [W1, pos_self] using h
  have hlen2 : W2.length = 1 := by
    simp [W2, Arc.of_adj]
  have hlen3 : W3.length = pos a1 ai - pos a1 p1i := by
    have hle : pos a1 p1i ≤ pos a1 ai := le_of_lt hp1_ai
    simpa [W3] using cycSegWalk_length_eq_pos_sub (cyc := cyc) hc
      (base := a1) (u := p1i) (v := ai) hle
  have huiL : pos a1 ui < L := pos_lt a1 ui
  have hmain : ((W1.append W2).append W3).length = L - 2 := by
    simp only [Walk.length_append]
    omega
  simpa only [betaPath, hW1, hW2, hW3] using hmain

theorem betaPath_support_mem_Cmem {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc) {a1 ai : Fin L}
    (huip1 : G.Adj (cyc (cSucc ai)) (cyc (cSucc (cSucc a1)))) {z : V}
    (hz : z ∈ (betaPath (H := H) hmax.1 huip1).support) :
    Cmem cyc z := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  set p1i : Fin L := cSucc (cSucc a1) with hp1i_def
  set ui : Fin L := cSucc ai with hui_def
  set W1 : G.Walk (cyc a1) (cyc ui) := (cycSegWalk hc ui a1).reverse with hW1
  set W2 : G.Walk (cyc ui) (cyc p1i) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) huip1).p with hW2
  set W3 : G.Walk (cyc p1i) (cyc ai) := cycSegWalk hc p1i ai with hW3
  have hz' : z ∈ ((W1.append W2).append W3).support := by
    simpa only [betaPath, hW1, hW2, hW3] using hz
  rw [mem_support_append3] at hz'
  rcases hz' with h | h | h
  · have hmem : z ∈ (cycSegWalk hc ui a1).support := by
      have := (mem_reverse_support (x := cyc ui) (y := cyc a1)
        (cycSegWalk hc ui a1)).mp (by simpa [W1] using h)
      exact this
    exact cycSegWalk_mem_Cmem hc _ _ hmem
  · have hz2 : z = cyc p1i := by
      simpa [W2] using (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) huip1 (z := z)).mp h
    exact ⟨p1i, hz2.symm⟩
  · exact cycSegWalk_tail_mem_Cmem hc _ _ (by simpa [W3] using h)

theorem betaPath_not_u1_support {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc) {a1 ai : Fin L}
    (huip1 : G.Adj (cyc (cSucc ai)) (cyc (cSucc (cSucc a1))))
    (hp1_ai : pos a1 (cSucc (cSucc a1)) < pos a1 ai)
    (hai_ui : pos a1 ai < pos a1 (cSucc ai)) :
    cyc (cSucc a1) ∉ (betaPath (H := H) hmax.1 huip1).support := by
  classical
  intro hmem
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  set p1i : Fin L := cSucc (cSucc a1) with hp1i_def
  set ui : Fin L := cSucc ai with hui_def
  set u1i : Fin L := cSucc a1 with hu1i_def
  set W1 : G.Walk (cyc a1) (cyc ui) := (cycSegWalk hc ui a1).reverse with hW1
  set W2 : G.Walk (cyc ui) (cyc p1i) :=
    (Arc.of_adj (G := G) (cyc := cyc) (H := H) huip1).p with hW2
  set W3 : G.Walk (cyc p1i) (cyc ai) := cycSegWalk hc p1i ai with hW3
  have hmem' : cyc u1i ∈ ((W1.append W2).append W3).support := by
    simpa only [betaPath, hW1, hW2, hW3, hu1i_def] using hmem
  rw [mem_support_append3] at hmem'
  have hp1pos : pos a1 p1i = 2 := pos_p1_eq hmax a1
  have hu1pos : pos a1 u1i = 1 := pos_u1_eq hmax a1
  rcases hmem' with h | h | h
  · have hrev : cyc u1i ∈ (cycSegWalk hc ui a1).support := by
      have := (mem_reverse_support (x := cyc ui) (y := cyc a1)
        (cycSegWalk hc ui a1)).mp (by simpa [W1] using h)
      exact this
    have hfd := (mem_cycSegWalk_iff (cyc := cyc) hc (i := ui) (j := a1) (t := u1i)).mp hrev
    have hgt : pos a1 u1i < pos a1 ui := by omega
    have h1 : fdist ui u1i = L - pos a1 ui + pos a1 u1i :=
      fdist_eq_wrap_of_pos_gt a1 ui u1i hgt
    have h2 : fdist ui a1 = L - pos a1 ui := by
      have hg : pos a1 a1 < pos a1 ui := by
        rw [pos_self]
        have := pos_lt a1 ai
        omega
      have h' := fdist_eq_wrap_of_pos_gt a1 ui a1 hg
      simpa [pos_self] using h'
    rw [h1, h2, hu1pos] at hfd
    have huiL := pos_lt a1 ui
    omega
  · have heq : cyc u1i = cyc p1i :=
      (mem_tail_arc_of_adj (G := G) (cyc := cyc) (H := H) huip1 (z := cyc u1i)).mp (by simpa [W2] using h)
    have hidx : u1i = p1i := hcyc heq
    have hp := congrArg (pos a1) hidx
    omega
  · have hle : pos a1 p1i ≤ pos a1 ai := le_of_lt hp1_ai
    have hm := (mem_cycSegWalk_tail_pos_of_le (cyc := cyc) hc
      (base := a1) (u := p1i) (v := ai) (t := u1i) hle).mp (by simpa [W3] using h)
    omega

theorem betaPath_support_eq {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc) {a1 ai : Fin L}
    (huip1 : G.Adj (cyc (cSucc ai)) (cyc (cSucc (cSucc a1))))
    (hp1_ai : pos a1 (cSucc (cSucc a1)) < pos a1 ai)
    (hai_ui : pos a1 ai < pos a1 (cSucc ai))
    {t : Fin L} :
    cyc t ∈ (betaPath (H := H) hmax.1 huip1).support ↔ t ≠ cSucc a1 := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hP := betaPath_isPath (H := H) hmax huip1 hp1_ai hai_ui
  have hlen := betaPath_length (H := H) hmax huip1 hp1_ai hai_ui
  have hnot := betaPath_not_u1_support (H := H) hmax huip1 hp1_ai hai_ui
  set P : G.Walk (cyc a1) (cyc ai) := betaPath (H := H) hmax.1 huip1 with hPdef
  have hsupplen : P.support.length = L - 1 := by
    have h := P.length_support
    rw [hlen] at h
    omega
  have hnodup : P.support.Nodup := hP.support_nodup
  set S : Finset V := (Finset.univ.erase (cSucc a1)).image cyc with hSdef
  have hScard : S.card = L - 1 := by
    rw [hSdef, Finset.card_image_of_injective]
    · simp
    · exact hcyc
  have hsub : P.support.toFinset ⊆ S := by
    intro z hz
    rw [List.mem_toFinset] at hz
    have hzC := betaPath_support_mem_Cmem (H := H) hmax huip1 (by simpa [hPdef] using hz)
    obtain ⟨s, hs⟩ := hzC
    rw [hSdef, Finset.mem_image]
    refine ⟨s, ?_, hs⟩
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro hs1
    apply hnot
    have hmemP : cyc s ∈ P.support := by rw [hs]; exact hz
    rw [hs1] at hmemP
    simpa [hPdef] using hmemP
  have hcardSupp : P.support.toFinset.card = L - 1 := by
    rw [List.toFinset_card_of_nodup hnodup, hsupplen]
  have heqS : P.support.toFinset = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hScard, hcardSupp])
  constructor
  · intro hmem ht
    rw [ht] at hmem
    exact hnot (by simpa [hPdef] using hmem)
  · intro ht
    have hmemS : cyc t ∈ S := by
      rw [hSdef, Finset.mem_image]
      refine ⟨t, ?_, rfl⟩
      rw [Finset.mem_erase]
      exact ⟨ht, Finset.mem_univ _⟩
    rw [← heqS, List.mem_toFinset] at hmemS
    simpa [hPdef] using hmemS

/-! ## Closing an omitted-`u_1` path through `H` -/

/-- If a simple path of length `L - 2` on the cycle joins two distinct attachments
and touches the cycle only, then every `H`-path through `H` with an interior vertex
between these attachments has length exactly `2`, i.e. uses exactly one vertex of
`H`.  Otherwise it would create a cycle longer than `C`. -/
theorem hpath_length_eq_two_of_omit_path {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a e : Fin L} {P : G.Walk (cyc a) (cyc e)}
    (hP : P.IsPath) (hlen : P.length = L - 2)
    (hPC : ∀ z ∈ P.support, Cmem cyc z)
    (hPgt : 1 < P.length)
    (ha : AttIdx G cyc H a) (he : AttIdx G cyc H e) (hae : a ≠ e)
    (W : HPath G cyc H (cyc a) (cyc e))
    {z : V} (hz : z ∈ W.p.support) (hza : z ≠ cyc a) (hze : z ≠ cyc e) :
    W.p.length = 2 := by
  classical
  have hge2 : 2 ≤ W.p.length := HPath.length_ge_two W hz hza hze
  by_contra hne
  have hgt2 : 2 < W.p.length := by omega
  have htailC : ∀ t ∈ P.support.tail, Cmem cyc t := fun t ht =>
    hPC t (List.mem_of_mem_tail ht)
  have hdisjHP : W.symm.p.support.tail.Disjoint P.support.tail :=
    W.symm.tail_disjoint_of_tail_C hdisj htailC (start_not_mem_tail hP)
  have hdisjTail : P.support.tail.Disjoint W.symm.p.support.tail := by
    intro t htP htW
    exact (List.disjoint_left.mp hdisjHP) htW htP
  have hQgt : 1 < W.symm.p.length := by
    have hrev : W.symm.p.length = W.p.length := by simp [HPath.symm]
    omega
  have hlong : L < P.length + W.symm.p.length := by
    have hrev : W.symm.p.length = W.p.length := by simp [HPath.symm]
    omega
  exact false_of_two_paths' hmax hP W.symm.isPath hdisjTail hPgt hQgt hlong

theorem alphaPath_HPath_length_two {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a1 b1 ai bi a0 b0 : Fin L}
    (hnext1 : IsNextAtt G cyc H a1 b1)
    (hnext0 : IsNextAtt G cyc H a0 b0)
    (hpip1 : G.Adj (cyc (cSucc (cSucc ai))) (cyc (cSucc (cSucc a1))))
    (hwui : G.Adj (cyc (cPred b0)) (cyc (cSucc ai)))
    (hp1_lt_w0 : pos a1 (cSucc (cSucc a1)) < pos a1 (cPred b0))
    (hw0_lt_b0 : pos a1 (cPred b0) < pos a1 b0)
    (hb0_le_ui : pos a1 b0 ≤ pos a1 (cSucc ai))
    (hui_lt_pi : pos a1 (cSucc ai) < pos a1 (cSucc (cSucc ai)))
    (W : HPath G cyc H (cyc a1) (cyc b0))
    {z : V} (hz : z ∈ W.p.support) (hza : z ≠ cyc a1) (hzb : z ≠ cyc b0) :
    W.p.length = 2 := by
  have hP := alphaPath_isPath (H := H) hmax hpip1 hwui
    hp1_lt_w0 hw0_lt_b0 hb0_le_ui hui_lt_pi
  have hlen := alphaPath_length (H := H) hmax hpip1 hwui
    hp1_lt_w0 hw0_lt_b0 hb0_le_ui hui_lt_pi
  have hPC : ∀ z ∈ (alphaPath (H := H) hmax.1 hpip1 hwui).support, Cmem cyc z :=
    fun z hz => alphaPath_support_mem_Cmem (H := H) hmax hpip1 hwui hz
  have hp1pos : pos a1 (cSucc (cSucc a1)) = 2 := pos_p1_eq hmax a1
  have hpiL := pos_lt a1 (cSucc (cSucc ai))
  have hPgt : 1 < (alphaPath (H := H) hmax.1 hpip1 hwui).length := by
    rw [hlen]
    omega
  have hae : a1 ≠ b0 := by
    intro hEq
    have hb0pos : pos a1 b0 = 0 := by rw [hEq, pos_self]
    omega
  exact hpath_length_eq_two_of_omit_path hmax hconn hdisj hP hlen hPC hPgt
    hnext1.att_a hnext0.att_b hae W hz hza hzb

theorem betaPath_HPath_length_two {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a1 b1 ai bi : Fin L}
    (hnext1 : IsNextAtt G cyc H a1 b1)
    (hnexti : IsNextAtt G cyc H ai bi)
    (huip1 : G.Adj (cyc (cSucc ai)) (cyc (cSucc (cSucc a1))))
    (hp1_ai : pos a1 (cSucc (cSucc a1)) < pos a1 ai)
    (hai_ui : pos a1 ai < pos a1 (cSucc ai))
    (W : HPath G cyc H (cyc a1) (cyc ai))
    {z : V} (hz : z ∈ W.p.support) (hza : z ≠ cyc a1) (hze : z ≠ cyc ai) :
    W.p.length = 2 := by
  have hP := betaPath_isPath (H := H) hmax huip1 hp1_ai hai_ui
  have hlen := betaPath_length (H := H) hmax huip1 hp1_ai hai_ui
  have hPC : ∀ z ∈ (betaPath (H := H) hmax.1 huip1).support, Cmem cyc z :=
    fun z hz => betaPath_support_mem_Cmem (H := H) hmax huip1 hz
  have hp1pos : pos a1 (cSucc (cSucc a1)) = 2 := pos_p1_eq hmax a1
  have huiL := pos_lt a1 (cSucc ai)
  have hPgt : 1 < (betaPath (H := H) hmax.1 huip1).length := by
    rw [hlen]
    omega
  have hae : a1 ≠ ai := by
    intro hEq
    have haipos : pos a1 ai = 0 := by rw [hEq, pos_self]
    omega
  exact hpath_length_eq_two_of_omit_path hmax hconn hdisj hP hlen hPC hPgt
    hnext1.att_a hnexti.att_a hae W hz hza hze

end ProofGen.Conjecture199.BJCompFinalPath
