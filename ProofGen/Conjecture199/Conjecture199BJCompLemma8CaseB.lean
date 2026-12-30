import ProofGen.Conjecture199.Conjecture199BJCompLemma8SepCard
import ProofGen.Conjecture199.Conjecture199BJCompSep

/-!
# WOWII Conjecture 199 - Lemma 8, Case B separator step (Module #85)

The separator contradiction at the end of Case B in Bigalke-Jung (1979)
Lemma 8: with `k` maximal (an arc `u_j → w_k` with `j < k`), Lemma 7' and (6)
show every arc leaving `C[u_k, w_k)` ends in
`V ∪ {w_k} - {v_{k+1}, v_j}`.  The separator
`S = (U \ {v_{k+1}, v_j}) ∪ {w_k}` has at most `r - 1 < r = z(G)` vertices
while the separated side `A` is nonempty, disjoint from `S`, closed under
edges avoiding `S`, and misses some vertex — contradiction via the
closed-set separator criterion (Module #63).

The closedness of `A` and the existence of the missed vertex are explicit
hypotheses (they are the outputs of (6) and Lemma 7' applied to the segment
`L_k`, to be discharged in the final assembly).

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

namespace ProofGen.Conjecture199.BJCompLemma8CaseB

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompSep
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 8, Case B separator step:** if the set `A` attached
to the segment `L_k` (consecutive attachments `k, kn`) is nonempty, disjoint
from the separator `S = (U \ {v_{k+1}, v_j}) ∪ {w_k}`, closed under edges
avoiding `S`, and misses a vertex outside `S`, then maximality/`z(G) = r`
is contradicted. -/
theorem lemma8_caseB_separator_false {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (USucc G cyc H).card = r)
    {k kn j : Fin L}
    (hnextk : IsNextAtt G cyc H k kn) (hj_att : AttIdx G cyc H j)
    (hjk : j ≠ k)
    {A : Finset V} (hAne : A.Nonempty)
    (hAdisj : Disjoint A
      (insert (cyc (cPred kn))
        (((USucc G cyc H).erase (cyc (cSucc k))).erase (cyc (cSucc j)))))
    (hB : ∃ b : V, b ∉ insert (cyc (cPred kn))
        (((USucc G cyc H).erase (cyc (cSucc k))).erase (cyc (cSucc j))) ∧
      b ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y →
      y ∉ insert (cyc (cPred kn))
        (((USucc G cyc H).erase (cyc (cSucc k))).erase (cyc (cSucc j))) →
      y ∈ A) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hk_att : AttIdx G cyc H k := hnextk.att_a
  have h1 : cyc (cSucc k) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨k, hk_att, rfl⟩
  have h2 : cyc (cSucc j) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨j, hj_att, rfl⟩
  have hne : cyc (cSucc j) ≠ cyc (cSucc k) :=
    fun h => hjk (cSucc_injective (hcyc h))
  have hr2 : 2 ≤ r := by
    have hlt := Finset.one_lt_card.mpr
      ⟨cyc (cSucc k), h1, cyc (cSucc j), h2, fun h => hne h.symm⟩
    omega
  have h2' : cyc (cSucc j) ∈ (USucc G cyc H).erase (cyc (cSucc k)) :=
    Finset.mem_erase.mpr ⟨hne, h2⟩
  have hcard1 : ((USucc G cyc H).erase (cyc (cSucc k))).card = r - 1 := by
    rw [Finset.card_erase_of_mem h1, hr]
  have hcard2 : (((USucc G cyc H).erase (cyc (cSucc k))).erase
      (cyc (cSucc j))).card = r - 1 - 1 := by
    rw [Finset.card_erase_of_mem h2', hcard1]
  have hSlt : (insert (cyc (cPred kn))
      (((USucc G cyc H).erase (cyc (cSucc k))).erase
        (cyc (cSucc j)))).card < r := by
    have hle := Finset.card_insert_le (cyc (cPred kn))
      (((USucc G cyc H).erase (cyc (cSucc k))).erase (cyc (cSucc j)))
    omega
  exact false_of_closed_finset_of_sep_lt hG hκ hSlt hAne hAdisj hB hclosed

end ProofGen.Conjecture199.BJCompLemma8CaseB
