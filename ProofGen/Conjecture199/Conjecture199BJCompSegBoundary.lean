import ProofGen.Conjecture199.Conjecture199BJCompCyclePartition
import ProofGen.Conjecture199.Conjecture199BJCompLemma4_6

/-!
# WOWII Conjecture 199 — Segment interior boundary without isolation (Module #150)

The cycle-neighbour boundary of a strict segment interior, under only the
chord arc `B0 : u_1 → w_1` (no isolated-clique hypothesis): every cycle
neighbour of an interior vertex `cyc x` (`InInner a b x`) outside
`inInnerFinset cyc a b` lies in
`insert (cyc (cSucc a)) (insert (cyc (cPred b)) (Vatt G cyc H))`.

Proof by `cycle_vertex_classify` (Module #99): successors and predecessors of
other segments and strict interiors of other segments are excluded outright
by (6) (`no_arc_inner_to_USucc_other`, `no_arc_inner_to_WPred_other`,
`no_arc_inner_to_other_inner`); attachments lie in `Vatt`; the two segment
endpoints are the inserted vertices.  This is the cycle-edge half of the
closedness needed for Lemma 8B / Lemma 9A separators.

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

namespace ProofGen.Conjecture199.BJCompSegBoundary

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma4_6
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Segment interior cycle boundary:** every cycle neighbour of a strict
interior vertex outside the interior finset lies in
`{u_1, w_1} ∪ V_att`. -/
theorem inInner_cycle_boundary {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {x k : Fin L} (hx : InInner a b x)
    (hadj : G.Adj (cyc x) (cyc k))
    (hk_not : cyc k ∉ inInnerFinset cyc a b) :
    cyc k ∈ insert (cyc (cSucc a)) (insert (cyc (cPred b)) (Vatt G cyc H)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  rcases cycle_vertex_classify hmax hcard_ne_one hAtt k with
    hk_att | ⟨c, c', hnextc, rfl⟩ | ⟨c, c', hnextc, rfl⟩ | ⟨c, c', hnextc, hkin⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (mem_Vatt.mpr ⟨k, hk_att, rfl⟩))
  · by_cases hca : c = a
    · subst hca
      exact Finset.mem_insert_self _ _
    · have hne : cyc (cSucc c) ≠ cyc (cSucc a) :=
        fun h => hca (cSucc_injective (hcyc h))
      exact (no_arc_inner_to_USucc_other hmax hconn hdisj hnext halpha B0 hx
        (mem_USucc.mpr ⟨c, hnextc.att_a, rfl⟩) hne (Arc.of_adj hadj)).elim
  · by_cases hcb : c' = b
    · subst hcb
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have hne : cyc (cPred c') ≠ cyc (cPred b) :=
        fun h => hcb (ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
          (hcyc h))
      exact (no_arc_inner_to_WPred_other hmax hconn hdisj hnext halpha B0 hx
        (mem_WPred.mpr ⟨c', hnextc.att_b, rfl⟩) hne (Arc.of_adj hadj)).elim
  · by_cases hca : c = a
    · subst hca
      have hb_eq : c' = b := by
        have h1 : fdist c c' ≤ fdist c b := hnextc.min hnext.att_b hnext.ne.symm
        have h2 : fdist c b ≤ fdist c c' := hnext.min hnextc.att_b hnextc.ne.symm
        exact pos_injective c (show fdist c c' = fdist c b by omega)
      subst hb_eq
      exact (hk_not (mem_inInnerFinset.mpr ⟨k, hkin, rfl⟩)).elim
    · exact (no_arc_inner_to_other_inner hmax hconn hdisj hnext hnextc hca
        halpha B0 hx hkin (Arc.of_adj hadj)).elim

end ProofGen.Conjecture199.BJCompSegBoundary
