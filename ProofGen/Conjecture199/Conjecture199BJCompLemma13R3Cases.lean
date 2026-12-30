import ProofGen.Conjecture199.Conjecture199BJCompLemma13LengthCases
import ProofGen.Conjecture199.Conjecture199BJCompLemma13AllLen1

/-!
# WOWII Conjecture 199 — Lemma 13 `r = 3` Short-Segment Classification (Module #115)

Combines Modules #111 (`BJCompLemma13Exact`), #112 (`BJCompLemma13AllLen1`),
#113 (`BJCompLemma13Cards`), and #114 (`BJCompLemma13LengthCases`) into one
clean classification theorem for the `r = |AttSet| = 3` short-segment regime:

Under `NotInK G` (1-toughness) and single off-cycle component `H`:
- **`L = 6`** (`|B ∩ C| = 3`, all length-1 segments) is **eliminated** by #112;
- **`L = 7`** satisfies `|B ∩ C| = 2`;
- **`L = 8`** satisfies `|B ∩ C| = 1`;
- **`L = 9`** satisfies `|B ∩ C| = 0` **and every consecutive attachment pair has
  exact length 2 (`fdist a b = 3`)**.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13R3Cases

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma13Exact
open ProofGen.Conjecture199.BJCompLemma13AllLen1
open ProofGen.Conjecture199.BJCompLemma13LengthCases
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 13 `r = 3` unified classification (Module #115):**
In the short-segment regime with `|AttSet| = 3`, `1`-toughness (`NotInK G`),
and a single off-cycle component `H`, `L = 6` is impossible, leaving exactly
`L = 7` (`|B ∩ C| = 2`), `L = 8` (`|B ∩ C| = 1`), or `L = 9` (`|B ∩ C| = 0`,
all segments of exact length 2). -/
theorem lemma13_r3_classification {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G) :
    (L = 7 ∧
      (((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L))).card = 2) ∨
    (L = 8 ∧
      (((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L))).card = 1) ∨
    (L = 9 ∧
      (((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L))).card = 0 ∧
      (∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b = 3)) := by
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hI := short_r3_intersection_card hmax hconn hdisj hr hshort
  rcases short_r3_len_cases hmax hconn hdisj hr hshort with h6 | h7 | h8 | h9
  · exact (all_len1_not_notInK_of_single_comp hmax hconn hdisj hHne hAtt
      (by omega) hsingle htough).elim
  · exact Or.inl ⟨h7, by omega⟩
  · exact Or.inr (Or.inl ⟨h8, by omega⟩)
  · exact Or.inr (Or.inr ⟨h9, by omega, fun a b hnext =>
      len2_of_short_all_and_len_eq hmax hconn hdisj (by omega) hAtt hshort
        (by omega) hnext⟩)

end ProofGen.Conjecture199.BJCompLemma13R3Cases

