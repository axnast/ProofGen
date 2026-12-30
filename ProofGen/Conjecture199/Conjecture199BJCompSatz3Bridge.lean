import ProofGen.Conjecture199.Conjecture199BJCompSetup
import ProofGen.Conjecture199.Conjecture199BJCompFinalStep4

/-!
# WOWII Conjecture 199 — Bigalke–Jung Satz 3 Global Bridge (Module #93)

Connects the global Bigalke–Jung (1979) Satz 3 hypotheses:
- `G.Connected`,
- `3 ≤ vertexConnectivity G`,
- `G.indepNum ≤ vertexConnectivity G + 1`,
- `cyc` is a longest cycle of length `L < Fintype.card V` (not Hamiltonian)

directly to the entire component-level pipeline:
`BJCompSetup.exists_regime_component` → `BJCompGlobalRegime.global_regime` →
`BJCompLemma14.lemma14` → `BJCompFinalDichotomy` → `BJCompFinalStep3` →
`BJCompFinalStep4.final_step4_isolated_clique_or_dichotomy`.

Conclusion: for ANY non-Hamiltonian longest cycle `cyc` in a 3-connected graph
with `α(G) ≤ κ(G) + 1`, there exists a connected off-cycle component `H` with
`κ(G) = |AttSet| ≥ 3`, `α(G) ≤ |AttSet| + 1`, and **at least one of**:
1. **Short-segment regime (`|L_i| ≤ 2`):** some consecutive attachment pair `(a, b)`
   satisfies `fdist a b ≤ 3` (this is the **Lemma 13 / Petersen** case in BJ Satz 3);
2. **Isolated clique segment:** some consecutive attachment segment `L_0 = C[u_{a0}, w_{b0}]`
   carries a chord `u_{a0} ~ w_{b0}` and satisfies `IsIsolatedCliqueSegment` (Lemma 4(4)–(6));
3. **Discharged `(µ)/(φ)` dichotomy:** there is a non-exceptional vertex `x ∈ U ∪ W`
   for which the full `(µ)/(φ)` edge dichotomy holds with zero remaining side-conditions.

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

namespace ProofGen.Conjecture199.BJCompSatz3Bridge

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompSetup
open ProofGen.Conjecture199.BJCompFinalDichotomy
open ProofGen.Conjecture199.BJCompFinalStep4
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Satz 3 Global Bridge (Module #93):**
Given a non-Hamiltonian longest cycle `cyc` in a 3-connected graph with
`α(G) ≤ κ(G) + 1`, constructs an off-cycle component `H` with `|AttSet| = κ(G) ≥ 3`
and yields the exact 3-way structural split:
1. a short segment (`fdist a b ≤ 3`, i.e., `|L_i| ≤ 2`),
2. an isolated clique segment (`IsIsolatedCliqueSegment`, Lemma 4(4)–(6)), or
3. a non-exceptional vertex `x ∈ U ∪ W` satisfying the fully discharged
   `(µ)/(φ)` dichotomy. -/
theorem satz3_global_three_way {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected)
    (hκ3 : 3 ≤ vertexConnectivity G)
    (hακ : G.indepNum ≤ vertexConnectivity G + 1)
    (hcard : L < Fintype.card V) :
    ∃ H : Finset V,
      H.Nonempty ∧
      (G.induce (H : Set V)).Connected ∧
      (∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) ∧
      (∀ x ∈ H, ∀ y, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y) ∧
      vertexConnectivity G = (AttSet G cyc H).card ∧
      AlphaLe G ((AttSet G cyc H).card + 1) ∧
      3 ≤ (AttSet G cyc H).card ∧
      ((∃ a b : Fin L, IsNextAtt G cyc H a b ∧ fdist a b ≤ 3) ∨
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
                 ∃ q2 ∈ Pstar G (revCyc cyc) H x, q1 ≠ q2 ∧ G.Adj q1 q2)))))) := by
  classical
  obtain ⟨H, hHne, hHconn, hHdisj, hHno, hEqκ, hAlpha, h3⟩ :=
    exists_regime_component hmax hG hκ3 hακ hcard
  refine ⟨H, hHne, hHconn, hHdisj, hHno, hEqκ, hAlpha, h3, ?_⟩
  by_cases hshort : ∃ a b : Fin L, IsNextAtt G cyc H a b ∧ fdist a b ≤ 3
  · exact Or.inl hshort
  · right
    have hfd4 : ∀ a b : Fin L, IsNextAtt G cyc H a b → 4 ≤ fdist a b := by
      intro a b hnb
      by_contra hlt
      exact hshort ⟨a, b, hnb, by omega⟩
    have hcard_ne_one : (AttSet G cyc H).card ≠ 1 := by omega
    obtain ⟨h, hhH⟩ := hHne
    have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
    have hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
        ∃ b : Fin L, IsNextAtt G cyc H a b := by
      intro a ha
      have hother : ∃ b : Fin L, AttIdx G cyc H b ∧ b ≠ a := by
        by_contra hno
        push Not at hno
        have hsub : AttSet G cyc H ⊆ {a} := by
          intro z hz
          simp only [Finset.mem_singleton]
          by_contra hne
          exact hne (hno z (mem_AttSet.mp hz))
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
      exact exists_isNextAtt ha hother
    exact final_step4_isolated_clique_or_dichotomy hmax hHconn hHdisj hAlpha
      hcard_ne_one hhH hAtt hnextAll hfd4

end ProofGen.Conjecture199.BJCompSatz3Bridge
