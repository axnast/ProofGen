import ProofGen.Conjecture199.Conjecture199BJCompShortSeg

/-!
# WOWII Conjecture 199 — Bigalke–Jung Satz 3 4-Way Decomposition (Module #95)

Combines `BJCompSatz3Bridge.satz3_global_three_way` (Module #93) with
`BJCompShortSeg.len1_or_len2_of_short` (Module #94) into the exact 4-way
unconditional structural decomposition for any non-Hamiltonian longest cycle
`cyc` in a 3-connected graph with `α(G) ≤ κ(G) + 1`:

1. **Length-1 segment (`|L_i| = 1`):** `fdist a b = 2`, `u_1 = w_1`, isolated
   from `H`, `U \ {u_1}`, and `W \ {w_1}`;
2. **Length-2 segment (`|L_i| = 2`):** `fdist a b = 3`, `u_1 ~ w_1` consecutive
   on `C`, `u_1` isolated from `H` and `U \ {u_1}`, `w_1` isolated from `H` and
   `W \ {w_1}` (exact input regime for Lemmas 11, 12, 12');
3. **Isolated clique segment (`|L_i| ≥ 3`):** `u_1 ~ w_1` chord, full clique
   on `C[u_1, w_1]` with strict interior isolated from `H`, `U \ {u_1}`,
   `W \ {w_1}`, and every other segment interior (Lemma 4(4)–(6));
4. **Discharged `(µ)/(φ)` dichotomy:** a non-exceptional `x ∈ U ∪ W` for which
   the full `(µ)/(φ)` edge dichotomy holds with zero remaining side-conditions.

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

namespace ProofGen.Conjecture199.BJCompSatz3FourWay

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompFinalDichotomy
open ProofGen.Conjecture199.BJCompFinalStep4
open ProofGen.Conjecture199.BJCompSatz3Bridge
open ProofGen.Conjecture199.BJCompShortSeg
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Satz 3 — 4-Way Unconditional Structural Decomposition (Module #95):**
For any non-Hamiltonian longest cycle `cyc` in a 3-connected graph with
`α(G) ≤ κ(G) + 1`, there exists an off-cycle component `H` with
`κ(G) = |AttSet| ≥ 3`, `α(G) ≤ |AttSet| + 1`, and at least one of the 4 cases:
1. a length-1 isolated segment (`fdist a b = 2`),
2. a length-2 consecutive-edge isolated segment (`fdist a b = 3`),
3. an isolated clique segment (`IsIsolatedCliqueSegment`, `|L_i| ≥ 3`), or
4. a non-exceptional `x ∈ U ∪ W` satisfying the fully discharged `(µ)/(φ)` dichotomy. -/
theorem satz3_global_four_way {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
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
      ((∃ a b : Fin L, IsNextAtt G cyc H a b ∧ fdist a b = 2 ∧
          cSucc a = cPred b ∧
          (∀ h ∈ H, ¬ G.Adj (cyc (cSucc a)) h) ∧
          (∀ u ∈ USucc G cyc H, u ≠ cyc (cSucc a) → ¬ G.Adj (cyc (cSucc a)) u) ∧
          (∀ w ∈ WPred G cyc H, w ≠ cyc (cPred b) → ¬ G.Adj (cyc (cSucc a)) w)) ∨
       (∃ a b : Fin L, IsNextAtt G cyc H a b ∧ fdist a b = 3 ∧
          cSucc (cSucc a) = cPred b ∧
          G.Adj (cyc (cSucc a)) (cyc (cPred b)) ∧
          (∀ h ∈ H, ¬ G.Adj (cyc (cSucc a)) h) ∧
          (∀ h ∈ H, ¬ G.Adj (cyc (cPred b)) h) ∧
          (∀ u ∈ USucc G cyc H, u ≠ cyc (cSucc a) → ¬ G.Adj (cyc (cSucc a)) u) ∧
          (∀ w ∈ WPred G cyc H, w ≠ cyc (cPred b) → ¬ G.Adj (cyc (cPred b)) w)) ∨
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
  obtain ⟨H, hHne, hHconn, hHdisj, hHno, hEqκ, hAlpha, h3, hsplit⟩ :=
    satz3_global_three_way hmax hG hκ3 hακ hcard
  refine ⟨H, hHne, hHconn, hHdisj, hHno, hEqκ, hAlpha, h3, ?_⟩
  rcases hsplit with ⟨a, b, hnext, hle⟩ | hclique | hdich
  · rcases len1_or_len2_of_short hmax hHconn hHdisj hnext hle with h1 | h2
    · exact Or.inl ⟨a, b, hnext, h1⟩
    · exact Or.inr (Or.inl ⟨a, b, hnext, h2⟩)
  · exact Or.inr (Or.inr (Or.inl hclique))
  · exact Or.inr (Or.inr (Or.inr hdich))

end ProofGen.Conjecture199.BJCompSatz3FourWay
