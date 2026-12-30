import ProofGen.Conjecture199.Conjecture199BJCompLemma8SepCard
import ProofGen.Conjecture199.Conjecture199BJCompSep

/-!
# WOWII Conjecture 199 - Lemma 9, Case A separator step (Module #86)

The separator contradiction in Case (I) of Bigalke-Jung (1979) Lemma 9: under
the assumption that there is no arc from `w_1` to `∪_{i≠1} L_i`, every arc
leaving `C(u_1, w_1]` ends in `V ∪ {u_1} - {v_1, v_{i+1}}` (by (6), (8) and
Lemma 7).  The separator `S = (U \ {v_1, v_{i+1}}) ∪ {u_1}` has
`|S| = r - 1 < r` (Module #83) while the separated side is nonempty, disjoint
from `S`, closed under edges avoiding `S`, and misses a vertex — contradiction
via Module #63.

Closedness and the missed-vertex witness are explicit hypotheses.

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

namespace ProofGen.Conjecture199.BJCompLemma9CaseA

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma8SepCard
open ProofGen.Conjecture199.BJCompSep
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 9, Case A separator step:** the separated side `A`
attached to `C(u_1, w_1]` cannot exist when `v_{i+1} ≠ v_1`. -/
theorem lemma9_caseA_separator_false {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (USucc G cyc H).card = r)
    {a jn : Fin L}
    (ha_att : AttIdx G cyc H a) (hj_att : AttIdx G cyc H jn)
    (hja : jn ≠ a) (hca : cyc a ∉ USucc G cyc H)
    {A : Finset V} (hAne : A.Nonempty)
    (hAdisj : Disjoint A
      (insert (cyc a)
        (((USucc G cyc H).erase (cyc (cSucc a))).erase (cyc (cSucc jn)))))
    (hB : ∃ b : V, b ∉ insert (cyc a)
        (((USucc G cyc H).erase (cyc (cSucc a))).erase (cyc (cSucc jn))) ∧
      b ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y →
      y ∉ insert (cyc a)
        (((USucc G cyc H).erase (cyc (cSucc a))).erase (cyc (cSucc jn))) →
      y ∈ A) :
    False := by
  classical
  have hSlt : (insert (cyc a)
      (((USucc G cyc H).erase (cyc (cSucc a))).erase
        (cyc (cSucc jn)))).card < r := by
    have h := card_separator_lt hmax ha_att hj_att hja hca
    omega
  exact false_of_closed_finset_of_sep_lt hG hκ hSlt hAne hAdisj hB hclosed

end ProofGen.Conjecture199.BJCompLemma9CaseA
