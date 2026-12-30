import ProofGen.Conjecture199.Conjecture199BJCompFinalPath

/-!
# WOWII Conjecture 199 - closing an omitted-`u_1` path through `H` (Module #70)

Given a simple path `P` of length `L - 2` along the cycle `cyc`, omitting a single
cycle index `a0`, and an `H`-path `W` of length `2` between the endpoints of `P`
(with one interior vertex `h ∈ H`), the concatenation `P.append W.symm.p` is a
cycle of length `L`.

This module constructs the resulting cycle embedding `closeCycle P W : Fin L → V`,
proves it is a cycle embedding and (relative to a longest cycle) again a longest
cycle, and identifies its vertex set: it contains every cycle vertex except
`cyc a0`, contains `h ∈ H`, and contains no other vertex.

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

namespace ProofGen.Conjecture199.BJCompCloseCycle

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompFinalPath

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Walks of length two -/

/-- A walk of length `2` from `x` to `y` has support `[x, h, y]` for its unique
interior vertex `h`. -/
lemma walk_support_eq_of_length_two {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hlen : p.length = 2) :
    ∃ h : V, p.support = [x, h, y] := by
  cases p with
  | nil => simp at hlen
  | cons h1 q =>
      cases q with
      | nil => simp at hlen
      | cons h2 q2 =>
          cases q2 with
          | nil => exact ⟨_, rfl⟩
          | cons h3 q3 => simp at hlen

/-- An `H`-path of length `2` has a single interior vertex `h ∈ H`, and its
support is `[x, h, y]`. -/
lemma hpath_support_eq_of_length_two {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x y : V} (W : HPath G cyc H x y) (hlen : W.p.length = 2) :
    ∃ h : V, W.p.support = [x, h, y] ∧ h ∈ H ∧ h ≠ x ∧ h ≠ y := by
  obtain ⟨h, hs⟩ := walk_support_eq_of_length_two hlen
  have hnd := W.isPath.support_nodup
  rw [hs] at hnd
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_cons.mp h1.2
  have hxh : x ≠ h := by
    intro hEq
    exact h1.1 (by rw [hEq]; exact List.mem_cons_self ..)
  have hhy : h ≠ y := by
    intro hEq
    exact h2.1 (by rw [hEq]; exact List.mem_cons_self ..)
  have hmem : h ∈ W.p.support := by
    rw [hs]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  exact ⟨h, hs, W.interior_H h hmem (Ne.symm hxh) hhy, Ne.symm hxh, hhy⟩

/-! ## The closed walk and its cycle embedding -/

/-- The closed walk `P` followed by the reverse of the `H`-path `W`; when
`P.length = L - 2` and `W.p.length = 2` it has length `L`. -/
noncomputable def closeWalk {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a e : Fin L} (P : G.Walk (cyc a) (cyc e))
    (W : HPath G cyc H (cyc a) (cyc e)) : G.Walk (cyc a) (cyc a) :=
  P.append W.symm.p

/-- The cycle embedding read off from `P.append W.symm.p` (as its successive
vertices `getVert 0, …, getVert (L - 1)`). -/
noncomputable def closeCycle {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a e : Fin L} (P : G.Walk (cyc a) (cyc e))
    (W : HPath G cyc H (cyc a) (cyc e)) : Fin L → V :=
  fun i => (closeWalk P W).getVert i.val

lemma closeWalk_length {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a e : Fin L} (P : G.Walk (cyc a) (cyc e))
    (W : HPath G cyc H (cyc a) (cyc e))
    (hPlen : P.length = L - 2) (hWlen : W.p.length = 2) (hL : 3 ≤ L) :
    (closeWalk P W).length = L := by
  rw [closeWalk, Walk.length_append, HPath.symm, Walk.length_reverse, hPlen, hWlen]
  omega

lemma closeWalk_isCycle {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a e : Fin L} (P : G.Walk (cyc a) (cyc e))
    (W : HPath G cyc H (cyc a) (cyc e))
    (hP : P.IsPath) (hPC : ∀ z ∈ P.support, Cmem cyc z)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hWlen : W.p.length = 2) :
    (closeWalk P W).IsCycle := by
  have htailC : ∀ t ∈ P.support.tail, Cmem cyc t := fun t ht =>
    hPC t (List.mem_of_mem_tail ht)
  have hdisjHP : W.symm.p.support.tail.Disjoint P.support.tail :=
    W.symm.tail_disjoint_of_tail_C hdisj htailC (start_not_mem_tail hP)
  have hdisj' : P.support.tail.Disjoint W.symm.p.support.tail := by
    intro t htP htW
    exact (List.disjoint_left.mp hdisjHP) htW htP
  have hlen : 1 < P.length ∨ 1 < W.symm.p.length := by
    right
    rw [HPath.symm, Walk.length_reverse, hWlen]
    omega
  exact hP.isCycle_append W.isPath.reverse hdisj' hlen

/-- The closed walk `closeWalk P W` gives a cycle embedding of length `L`. -/
theorem closeCycle_isCycleEmb {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a e : Fin L} (P : G.Walk (cyc a) (cyc e))
    (W : HPath G cyc H (cyc a) (cyc e))
    (hL : 3 ≤ L) (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hP : P.IsPath) (hPC : ∀ z ∈ P.support, Cmem cyc z)
    (hPlen : P.length = L - 2) (hWlen : W.p.length = 2) :
    IsCycleEmb G L (closeCycle P W) := by
  have hcyc : (closeWalk P W).IsCycle :=
    closeWalk_isCycle P W hP hPC hdisj hWlen
  have hlen : (closeWalk P W).length = L :=
    closeWalk_length P W hPlen hWlen hL
  refine ⟨hL, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hi : i.val ≤ (closeWalk P W).length - 1 := by omega
    have hj : j.val ≤ (closeWalk P W).length - 1 := by omega
    exact hcyc.getVert_injOn' hi hj hij
  · intro i
    have hiL : i.val < L := i.isLt
    by_cases hlast : i.val + 1 < L
    · have hsucc : (cSucc i).val = i.val + 1 := by
        change (i.val + 1) % L = i.val + 1
        exact Nat.mod_eq_of_lt hlast
      have hltw : i.val < (closeWalk P W).length := by omega
      have hadj := (closeWalk P W).adj_getVert_succ hltw
      change G.Adj ((closeWalk P W).getVert i.val)
        ((closeWalk P W).getVert (cSucc i).val)
      rw [hsucc]
      exact hadj
    · have hEQ : i.val + 1 = L := by omega
      have hsucc : (cSucc i).val = 0 := by
        change (i.val + 1) % L = 0
        rw [hEQ, Nat.mod_self]
      have h1 : i.val = (closeWalk P W).length - 1 := by omega
      have hadj := (closeWalk P W).adj_getVert_succ
        (i := (closeWalk P W).length - 1) (by omega)
      have hstep : (closeWalk P W).length - 1 + 1 = (closeWalk P W).length := by omega
      rw [hstep] at hadj
      have h0 : (closeWalk P W).getVert 0 = (closeWalk P W).getVert (closeWalk P W).length := by
        rw [Walk.getVert_zero, Walk.getVert_length]
      change G.Adj ((closeWalk P W).getVert i.val)
        ((closeWalk P W).getVert (cSucc i).val)
      rw [hsucc, h1, h0]
      exact hadj

/-- A closed cycle of length `L` obtained this way is again a longest cycle when
`cyc` was longest. -/
theorem closeCycle_isLongest {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a e : Fin L} (P : G.Walk (cyc a) (cyc e))
    (W : HPath G cyc H (cyc a) (cyc e))
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hP : P.IsPath) (hPC : ∀ z ∈ P.support, Cmem cyc z)
    (hPlen : P.length = L - 2) (hWlen : W.p.length = 2) :
    IsLongestCycle G L (closeCycle P W) :=
  ⟨closeCycle_isCycleEmb P W hmax.1.1 hdisj hP hPC hPlen hWlen,
    fun L' cyc' hc' => hmax.2 L' cyc' hc'⟩

/-! ## Vertex set of the closed cycle -/

/-- Membership in the range of `closeCycle P W` is membership in the support of
`closeWalk P W`. -/
lemma mem_closeCycle_iff_support {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a e : Fin L} (P : G.Walk (cyc a) (cyc e))
    (W : HPath G cyc H (cyc a) (cyc e))
    (hL : 3 ≤ L) (hPlen : P.length = L - 2) (hWlen : W.p.length = 2) {z : V} :
    (∃ i : Fin L, closeCycle P W i = z) ↔ z ∈ (closeWalk P W).support := by
  have hlen : (closeWalk P W).length = L := closeWalk_length P W hPlen hWlen hL
  constructor
  · rintro ⟨i, rfl⟩
    exact (closeWalk P W).getVert_mem_support i.val
  · intro hz
    obtain ⟨n, hn, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    by_cases hlt : n < L
    · refine ⟨⟨n, hlt⟩, ?_⟩
      exact hn
    · have hnL : n = L := by omega
      refine ⟨⟨0, by omega⟩, ?_⟩
      change (closeWalk P W).getVert 0 = z
      rw [← hn, hnL]
      have h0 : (closeWalk P W).getVert L = (closeWalk P W).getVert 0 := by
        have hle : (closeWalk P W).length ≤ L := by omega
        rw [Walk.getVert_of_length_le (closeWalk P W) hle, Walk.getVert_zero]
      exact h0.symm

/-- The support of `closeWalk P W` is the support of `P` together with the
interior vertex `h` of `W`. -/
lemma mem_support_closeWalk_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a e : Fin L} (P : G.Walk (cyc a) (cyc e))
    (W : HPath G cyc H (cyc a) (cyc e))
    {h : V} (hWsupp : W.p.support = [cyc a, h, cyc e]) {z : V} :
    z ∈ (closeWalk P W).support ↔ z ∈ P.support ∨ z = h := by
  have hsym : W.symm.p.support = [cyc e, h, cyc a] := by
    change W.p.reverse.support = _
    rw [Walk.support_reverse, hWsupp]
    simp
  have htail : W.symm.p.support.tail = [h, cyc a] := by
    rw [hsym]
    simp
  rw [closeWalk, Walk.support_append, htail]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h1 | h2 | h3)
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inl (h3 ▸ P.start_mem_support)
  · rintro (h1 | h2)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

/-- A cycle vertex `cyc t` lies on `closeCycle P W` exactly when it lies on `P`. -/
theorem mem_closeCycle_iff_Cmem {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a e : Fin L} (P : G.Walk (cyc a) (cyc e))
    (W : HPath G cyc H (cyc a) (cyc e))
    (hL : 3 ≤ L) (hPlen : P.length = L - 2) (hWlen : W.p.length = 2)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) {t : Fin L} :
    (∃ i : Fin L, closeCycle P W i = cyc t) ↔ cyc t ∈ P.support := by
  obtain ⟨h, hs, hH, hhx, hhy⟩ := hpath_support_eq_of_length_two W hWlen
  rw [mem_closeCycle_iff_support P W hL hPlen hWlen,
    mem_support_closeWalk_iff P W hs]
  constructor
  · rintro (h1 | h2)
    · exact h1
    · exact absurd h2.symm (hdisj h hH t)
  · intro h1
    exact Or.inl h1

/-- If `P` omits exactly the cycle vertex `cyc a0`, then `closeCycle P W` contains
every cycle vertex except `cyc a0`, contains the interior vertex `h ∈ H` of `W`,
and no other vertices. -/
theorem closeCycle_omits {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a e : Fin L} (P : G.Walk (cyc a) (cyc e))
    (W : HPath G cyc H (cyc a) (cyc e))
    (hL : 3 ≤ L) (hPlen : P.length = L - 2) (hWlen : W.p.length = 2)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a0 : Fin L} (hPsupp : ∀ t : Fin L, cyc t ∈ P.support ↔ t ≠ a0) :
    (∀ t : Fin L, (∃ i : Fin L, closeCycle P W i = cyc t) ↔ t ≠ a0) ∧
      ∃ h : V, h ∈ H ∧ (∃ i : Fin L, closeCycle P W i = h) ∧
        ∀ t : Fin L, cyc t ≠ h := by
  obtain ⟨h, hs, hH, hhx, hhy⟩ := hpath_support_eq_of_length_two W hWlen
  refine ⟨fun t => ?_, h, hH, ?_, ?_⟩
  · rw [mem_closeCycle_iff_Cmem P W hL hPlen hWlen hdisj, hPsupp t]
  · exact (mem_closeCycle_iff_support P W hL hPlen hWlen).mpr
      ((mem_support_closeWalk_iff P W hs).mpr (Or.inr rfl))
  · intro t ht
    exact hdisj h hH t ht.symm

/-! ## Instances for the two final Satz 3 paths -/

/-- Case `(alpha)`: closing `alphaPath` through an `H`-path of length `2` yields a
cycle omitting exactly `u_1 = cyc (cSucc a_1)` and containing exactly one interior
vertex `h ∈ H`. -/
theorem alphaPath_closeCycle_omits {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a1 ai b0 : Fin L}
    (hpip1 : G.Adj (cyc (cSucc (cSucc ai))) (cyc (cSucc (cSucc a1))))
    (hwui : G.Adj (cyc (cPred b0)) (cyc (cSucc ai)))
    (hp1_lt_w0 : pos a1 (cSucc (cSucc a1)) < pos a1 (cPred b0))
    (hw0_lt_b0 : pos a1 (cPred b0) < pos a1 b0)
    (hb0_le_ui : pos a1 b0 ≤ pos a1 (cSucc ai))
    (hui_lt_pi : pos a1 (cSucc ai) < pos a1 (cSucc (cSucc ai)))
    (W : HPath G cyc H (cyc a1) (cyc b0)) (hWlen : W.p.length = 2) :
    (∀ t : Fin L, (∃ i : Fin L,
        closeCycle (alphaPath (H := H) hmax.1 hpip1 hwui) W i = cyc t) ↔
          t ≠ cSucc a1) ∧
      ∃ h : V, h ∈ H ∧ (∃ i : Fin L,
        closeCycle (alphaPath (H := H) hmax.1 hpip1 hwui) W i = h) ∧
        ∀ t : Fin L, cyc t ≠ h := by
  have hL : 3 ≤ L := hmax.1.1
  have hPlen := alphaPath_length (H := H) hmax hpip1 hwui
    hp1_lt_w0 hw0_lt_b0 hb0_le_ui hui_lt_pi
  have hPsupp := fun t => (alphaPath_support_eq (H := H) hmax hpip1 hwui
    hp1_lt_w0 hw0_lt_b0 hb0_le_ui hui_lt_pi (t := t))
  exact closeCycle_omits _ W hL hPlen hWlen hdisj hPsupp

/-- Case `(beta)`: closing `betaPath` through an `H`-path of length `2` yields a
cycle omitting exactly `u_1 = cyc (cSucc a_1)` and containing exactly one interior
vertex `h ∈ H`. -/
theorem betaPath_closeCycle_omits {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a1 ai : Fin L}
    (huip1 : G.Adj (cyc (cSucc ai)) (cyc (cSucc (cSucc a1))))
    (hp1_ai : pos a1 (cSucc (cSucc a1)) < pos a1 ai)
    (hai_ui : pos a1 ai < pos a1 (cSucc ai))
    (W : HPath G cyc H (cyc a1) (cyc ai)) (hWlen : W.p.length = 2) :
    (∀ t : Fin L, (∃ i : Fin L,
        closeCycle (betaPath (H := H) hmax.1 huip1) W i = cyc t) ↔
          t ≠ cSucc a1) ∧
      ∃ h : V, h ∈ H ∧ (∃ i : Fin L,
        closeCycle (betaPath (H := H) hmax.1 huip1) W i = h) ∧
        ∀ t : Fin L, cyc t ≠ h := by
  have hL : 3 ≤ L := hmax.1.1
  have hPlen := betaPath_length (H := H) hmax huip1 hp1_ai hai_ui
  have hPsupp := fun t => (betaPath_support_eq (H := H) hmax huip1 hp1_ai hai_ui
    (t := t))
  exact closeCycle_omits _ W hL hPlen hWlen hdisj hPsupp

end ProofGen.Conjecture199.BJCompCloseCycle
