import ProofGen.Conjecture199.Conjecture199BJCompFinalStep3
import ProofGen.Conjecture199.Conjecture199BJCompLemma4_6

/-!
# WOWII Conjecture 199 — Bigalke–Jung Final Argument Step 4 (Module #92)

Packages the Lemma 4 clique & isolation consequences directly into the chord branch of
`BJCompFinalStep3.final_dichotomy_fully_discharged` (Module #91):

If a segment `L_0 = C[u_{a0}, w_{b0}]` satisfies `G.Adj (cyc (cSucc a0)) (cyc (cPred b0))`,
then by `BJCompLemma4.lemma4_4`, `lemma4_5`, `no_arc_inner_to_USucc_other`,
`no_arc_inner_to_WPred_other`, and `BJCompLemma4_6.no_arc_inner_to_other_inner`:
1. Both `u_{a0}` and `w_{b0}` are adjacent to every strict interior vertex `x` of `L_0`;
2. The strict interior of `L_0` is a clique;
3. No strict interior vertex of `L_0` is adjacent to any `h ∈ H`, any `u ∈ U \ {u_{a0}}`,
   any `w ∈ W \ {w_{b0}}`, or any strict interior vertex of another segment `L_c` (`c ≠ a0`).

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

namespace ProofGen.Conjecture199.BJCompFinalStep4

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma4_6
open ProofGen.Conjecture199.BJCompFinalDichotomy
open ProofGen.Conjecture199.BJCompFinalStep3
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A strict interior vertex of a consecutive attachment segment is not an
attachment vertex (hence has no neighbor in `H`). -/
lemma not_adj_H_of_inInner {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b x : Fin L}
    (hnext : IsNextAtt G cyc H a b) (hx : InInner a b x)
    {h : V} (hh : h ∈ H) : ¬ G.Adj (cyc x) h := by
  intro hadj
  have hx_att : AttIdx G cyc H x := ⟨h, hh, hadj⟩
  have hxa : x ≠ a := hx.ne_zero
  have hmin : fdist a b ≤ fdist a x := hnext.min hx_att hxa
  have hlt : fdist a x < fdist a b := by
    have h2 := hx.2.2
    omega
  omega

/-- Full clique-and-isolation package for a segment `L_0 = C[u_{a0}, w_{b0}]`
carrying a chord `u_{a0} ~ w_{b0}` (Bigalke–Jung Lemma 4(4), 4(5), 4(6)). -/
def IsIsolatedCliqueSegment (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (a0 b0 : Fin L) : Prop :=
  IsNextAtt G cyc H a0 b0 ∧
  G.Adj (cyc (cSucc a0)) (cyc (cPred b0)) ∧
  (∀ t : Fin L, InInner a0 b0 t →
    G.Adj (cyc t) (cyc (cPred b0)) ∧ G.Adj (cyc t) (cyc (cSucc a0))) ∧
  (∀ x y : Fin L, InInner a0 b0 x → InInner a0 b0 y → x ≠ y →
    G.Adj (cyc x) (cyc y)) ∧
  (∀ x : Fin L, InInner a0 b0 x →
    (∀ h ∈ H, ¬ G.Adj (cyc x) h) ∧
    (∀ u ∈ USucc G cyc H, u ≠ cyc (cSucc a0) → ¬ G.Adj (cyc x) u) ∧
    (∀ w ∈ WPred G cyc H, w ≠ cyc (cPred b0) → ¬ G.Adj (cyc x) w) ∧
    (∀ c c' y : Fin L, IsNextAtt G cyc H c c' → c ≠ a0 →
      InInner c c' y → ¬ G.Adj (cyc x) (cyc y)))

/-- Any chord `u_{a0} ~ w_{b0}` on a consecutive attachment segment yields an
`IsIsolatedCliqueSegment` (zero extra hypotheses beyond Lemma 4). -/
theorem isolatedCliqueSegment_of_chord {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {a0 b0 : Fin L} (hnext0 : IsNextAtt G cyc H a0 b0)
    (hadj : G.Adj (cyc (cSucc a0)) (cyc (cPred b0))) :
    IsIsolatedCliqueSegment G cyc H a0 b0 := by
  have B0 : Arc G cyc H (cyc (cSucc a0)) (cyc (cPred b0)) := Arc.of_adj hadj
  refine ⟨hnext0, hadj, ?_, ?_, ?_⟩
  · intro t ht
    exact lemma4_4 hmax hconn hdisj hnext0 halpha B0 ht
  · intro x y hx hy hxy
    exact lemma4_5 hmax hconn hdisj hnext0 halpha B0 hx hy hxy
  · intro x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h hh
      exact not_adj_H_of_inInner hnext0 hx hh
    · intro u hu hune hxu
      exact no_arc_inner_to_USucc_other hmax hconn hdisj hnext0 halpha B0 hx hu hune
        (Arc.of_adj hxu)
    · intro w hw hwne hxw
      exact no_arc_inner_to_WPred_other hmax hconn hdisj hnext0 halpha B0 hx hw hwne
        (Arc.of_adj hxw)
    · intro c c' y hcnext hca hy hxy
      exact no_arc_inner_to_other_inner hmax hconn hdisj hnext0 hcnext hca halpha B0
        hx hy (Arc.of_adj hxy)

/-- **Module #92 main theorem:** Combining `final_dichotomy_fully_discharged`
(Module #91) with Lemma 4(4)–(6), under `AlphaLe G (|AttSet| + 1)`,
`|AttSet| ≠ 1`, `h ∈ H`, and `|Lᵢ| ≥ 3` (`fdist ≥ 4`):
- **Either** some segment is an isolated clique segment (`IsIsolatedCliqueSegment`),
- **Or** there is a non-exceptional `x ∈ U ∪ W` satisfying the fully discharged
  `(µ)/(φ)` dichotomy with zero remaining side-conditions. -/
theorem final_step4_isolated_clique_or_dichotomy {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    {h : V} (hhH : h ∈ H)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hfd4 : ∀ a b : Fin L, IsNextAtt G cyc H a b → 4 ≤ fdist a b) :
    (∃ a0 b0 : Fin L, IsIsolatedCliqueSegment G cyc H a0 b0) ∨
    (∃ x : V, x ∈ USucc G cyc H ∪ WPred G cyc H ∧ ¬ IsExcVertex G cyc H x ∧
      ((x ∈ WPred G cyc H ∧
          ((∃ p ∈ Pstar G cyc H x,
              ∃ u ∈ USucc G cyc H \ Ustar G cyc H x, G.Adj p u) ∨
           (∃ p1 ∈ Pstar G cyc H x,
              ∃ p2 ∈ Pstar G cyc H x, p1 ≠ p2 ∧ G.Adj p1 p2))) ∨
       (x ∈ USucc G cyc H ∧
          ((∃ q ∈ Pstar G (revCyc cyc) H x,
              ∃ w ∈ WPred G cyc H \ Ustar G (revCyc cyc) H x, G.Adj q w) ∨
           (∃ q1 ∈ Pstar G (revCyc cyc) H x,
              ∃ q2 ∈ Pstar G (revCyc cyc) H x, q1 ≠ q2 ∧ G.Adj q1 q2))))) := by
  rcases final_dichotomy_fully_discharged hmax hconn hdisj halpha hcard_ne_one
    hhH hAtt hnextAll hfd4 with ⟨a0, b0, hnext0, hadj⟩ | hdich
  · exact Or.inl ⟨a0, b0, isolatedCliqueSegment_of_chord hmax hconn hdisj halpha hnext0 hadj⟩
  · exact Or.inr hdich

end ProofGen.Conjecture199.BJCompFinalStep4
