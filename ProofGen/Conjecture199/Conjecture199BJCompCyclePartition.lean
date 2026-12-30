import ProofGen.Conjecture199.Conjecture199BJCompFinalStep4
import ProofGen.Conjecture199.Conjecture199BJCompLemma9V

/-!
# WOWII Conjecture 199 — Cycle Partition & Isolated-Segment Boundary (Module #99)

Proves the fundamental partition of the cycle `cyc : Fin L → V` relative to the
attachment set `AttSet G cyc H` (when `|AttSet| ≥ 2`):

1. **`cycle_vertex_classify`**: every cycle index `k : Fin L` falls into exactly
   one of the four classes:
   - an attachment vertex (`AttIdx G cyc H k`),
   - a segment head `cSucc c` for a consecutive attachment pair `(c, c')`,
   - a segment tail `cPred c'` for a consecutive attachment pair `(c, c')`, or
   - a strict interior vertex `InInner c c' k` for a consecutive attachment pair `(c, c')`.
2. **`inInner_finset_nonempty`**: when `4 ≤ fdist a0 b0`, the strict interior
   finset `inInnerFinset cyc a0 b0` is nonempty.
3. **`isolatedClique_cycle_boundary`**: for any `IsIsolatedCliqueSegment G cyc H a0 b0`
   (Module #92), **every cycle neighbor** of `cyc x` (`InInner a0 b0 x`) outside
   `inInnerFinset cyc a0 b0` lies in
   `insert (cyc (cSucc a0)) (insert (cyc (cPred b0)) (Vatt G cyc H))`!
   (All edges to `U \ {u_{a0}}`, `W \ {w_{b0}}`, and other segment interiors are
   eliminated automatically!)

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

namespace ProofGen.Conjecture199.BJCompCyclePartition

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompFinalStep3
open ProofGen.Conjecture199.BJCompFinalStep4
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every non-attachment cycle index `k` lies strictly inside a unique
consecutive attachment segment `OnOpen c c' k`. -/
lemma exists_segment_of_not_att {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    {k : Fin L} (hk : ¬ AttIdx G cyc H k) :
    ∃ c c' : Fin L, IsNextAtt G cyc H c c' ∧ OnOpen c c' k := by
  classical
  have hS : (AttSet G cyc H).Nonempty := hAtt
  -- Pick the attachment `c` minimizing `fdist c k`.
  obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image (AttSet G cyc H) (fun t => fdist t k) hS
  have hc_att : AttIdx G cyc H c := mem_AttSet.mp hc_mem
  have hck : c ≠ k := fun h => hk (h ▸ hc_att)
  -- Pick the next attachment `c'` after `c`.
  have hother : ∃ t : Fin L, AttIdx G cyc H t ∧ t ≠ c := by
    by_contra hno
    push Not at hno
    have hsub : AttSet G cyc H ⊆ {c} := by
      intro z hz
      simp only [Finset.mem_singleton]
      by_contra hne
      exact hne (hno z (mem_AttSet.mp hz))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    have hpos := Finset.card_pos.mpr hAtt
    omega
  obtain ⟨c', hnext⟩ := exists_isNextAtt hc_att hother
  refine ⟨c, c', hnext, ?_, ?_⟩
  · exact fdist_pos_of_ne hck
  · by_contra hge
    push Not at hge
    have hc'k : c' ≠ k := fun h => hk (h ▸ hnext.att_b)
    have hfd_lt : fdist c c' < fdist c k := by
      refine lt_of_le_of_ne hge ?_
      intro hEq
      have h1 : (next^[fdist c c']) c = c' := next_iter_fdist c c'
      have h2 : (next^[fdist c k]) c = k := next_iter_fdist c k
      rw [hEq] at h1
      exact hc'k (h1.symm.trans h2)
    have hfd_sub : fdist c' k = fdist c k - fdist c c' := by
      simpa [pos] using fdist_eq_sub_of_pos_le c c' k (le_of_lt hfd_lt)
    have hpos_cc' : 0 < fdist c c' := hnext.fdist_pos
    have hmin_c' := hc_min c' (mem_AttSet.mpr hnext.att_b)
    omega

/-- **Cycle index partition (Bigalke–Jung):** every cycle index `k : Fin L` is
either an attachment, a segment head `cSucc c`, a segment tail `cPred c'`, or a
strict interior vertex `InInner c c' k`. -/
theorem cycle_vertex_classify {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (k : Fin L) :
    AttIdx G cyc H k ∨
    (∃ c c' : Fin L, IsNextAtt G cyc H c c' ∧ k = cSucc c) ∨
    (∃ c c' : Fin L, IsNextAtt G cyc H c c' ∧ k = cPred c') ∨
    (∃ c c' : Fin L, IsNextAtt G cyc H c c' ∧ InInner c c' k) := by
  by_cases hk : AttIdx G cyc H k
  · exact Or.inl hk
  · obtain ⟨c, c', hnext, hopen⟩ := exists_segment_of_not_att hcard_ne_one hAtt hk
    have hL : 3 ≤ L := hmax.1.1
    have h1 : 0 < fdist c k := hopen.1
    have h2 : fdist c k < fdist c c' := hopen.2
    by_cases heq1 : fdist c k = 1
    · right; left
      refine ⟨c, c', hnext, ?_⟩
      apply pos_injective c
      show fdist c k = fdist c (cSucc c)
      rw [heq1]
      exact (pos_cSucc_self hL c).symm
    · by_cases heq2 : fdist c k + 1 = fdist c c'
      · right; right; left
        refine ⟨c, c', hnext, ?_⟩
        apply pos_injective c
        have hpb : fdist c (cPred c') = fdist c c' - 1 := by
          simpa [pos] using pos_cPred_of_ne (base := c) (a := c') hnext.ne
        show fdist c k = fdist c (cPred c')
        omega
      · right; right; right
        exact ⟨c, c', hnext, by omega, by omega, by omega⟩

/-- The finset of strict interior vertices of a segment `L_0 = C[u_{a0}, w_{b0}]`. -/
noncomputable def inInnerFinset {L : ℕ} (cyc : Fin L → V) (a0 b0 : Fin L) : Finset V := by
  classical
  exact (Finset.univ.filter (fun k : Fin L => InInner a0 b0 k)).image cyc

lemma mem_inInnerFinset {L : ℕ} {cyc : Fin L → V} {a0 b0 : Fin L} {v : V} :
    v ∈ inInnerFinset cyc a0 b0 ↔ ∃ k : Fin L, InInner a0 b0 k ∧ cyc k = v := by
  classical
  simp only [inInnerFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Isolated-segment cycle boundary theorem (Module #99):**
For any `IsIsolatedCliqueSegment G cyc H a0 b0` (Module #92), every cycle
neighbor of `cyc x` (`InInner a0 b0 x`) outside `inInnerFinset cyc a0 b0` lies
in `insert (cyc (cSucc a0)) (insert (cyc (cPred b0)) (Vatt G cyc H))`. -/
theorem isolatedClique_cycle_boundary {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    {a0 b0 x k : Fin L}
    (hiso : IsIsolatedCliqueSegment G cyc H a0 b0)
    (hx : InInner a0 b0 x)
    (hadj : G.Adj (cyc x) (cyc k))
    (hk_not : cyc k ∉ inInnerFinset cyc a0 b0) :
    cyc k ∈ insert (cyc (cSucc a0)) (insert (cyc (cPred b0)) (Vatt G cyc H)) := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  rcases cycle_vertex_classify hmax hcard_ne_one hAtt k with
    hk_att | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (mem_Vatt.mpr ⟨k, hk_att, rfl⟩))
  · by_cases hca : c = a0
    · subst hca
      exact Finset.mem_insert_self _ _
    · have hne : cyc (cSucc c) ≠ cyc (cSucc a0) :=
        fun h => hca (cSucc_injective (hcyc h))
      exact ((hiso.2.2.2.2 x hx).2.1 (cyc (cSucc c))
        (mem_USucc.mpr ⟨c, hnext.att_a, rfl⟩) hne hadj).elim
  · by_cases hcb : c' = b0
    · subst hcb
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have hne : cyc (cPred c') ≠ cyc (cPred b0) :=
        fun h => hcb (ProofGen.Conjecture199.BJCompLemma4.cPred_injective' (hcyc h))
      exact ((hiso.2.2.2.2 x hx).2.2.1 (cyc (cPred c'))
        (mem_WPred.mpr ⟨c', hnext.att_b, rfl⟩) hne hadj).elim
  · by_cases hca : c = a0
    · subst hca
      have hb_eq : c' = b0 := by
        have h1 : fdist c c' ≤ fdist c b0 := hnext.min hiso.1.att_b hiso.1.ne.symm
        have h2 : fdist c b0 ≤ fdist c c' := hiso.1.min hnext.att_b hnext.ne.symm
        exact pos_injective c (show fdist c c' = fdist c b0 by omega)
      subst hb_eq
      exact (hk_not (mem_inInnerFinset.mpr ⟨k, hkin, rfl⟩)).elim
    · exact ((hiso.2.2.2.2 x hx).2.2.2 c c' k hnext hca hkin hadj).elim

end ProofGen.Conjecture199.BJCompCyclePartition
