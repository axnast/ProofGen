import ProofGen.Conjecture199.Conjecture199BJCompLemma13Adj2U1W2
import ProofGen.Conjecture199.Conjecture199BJCompLemma13CrossEdge

/-!
# WOWII Conjecture 199 — All-`r` `Cone G`, `L = 2r + 2` Shared-`i0` Structure (Module #166)

Combines Module #118 (`short_len_2r_add_2_cross_edge`), Module #164
(`false_of_adj_len2_and_len1_edge`), and Module #165
(`false_of_adj_len2_u1w2_and_u2b2`, `false_of_adj_len2_u1w2_and_w1a1`) for
**ALL `r ≥ 3`** in `Cone G`, `L = 2r + 2`, when the two length-2 segments
share the universal attachment `i0`:
- Segment `(a1, u1, w1, i0)` (`pos a1 i0 = 3`)
- Segment `(i0, u2, w2, b2)` (`pos a1 b2 = 6`)
- At least one length-1 segment `(p, s, q)` in `C[b2, a1]` (`6 ≤ pos a1 p`, `pos a1 p + 2 ≤ L`).

Since `cyc i0` is universal, **`G.Adj (cyc i0) (cyc s)` holds automatically**, so:
1. **`¬ G.Adj (cyc w1) (cyc u2)`** (immediately by Module #164),
2. **`G.Adj (cyc u1) (cyc w2)`** is forced unconditionally (by Module #118),
3. **`¬ G.Adj (cyc u2) (cyc b2)`** (immediately by Module #165),
4. **`¬ G.Adj (cyc w1) (cyc a1)`** (immediately by Module #165).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2Shared

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma13CrossEdge
open ProofGen.Conjecture199.BJCompLemma13Adj2
open ProofGen.Conjecture199.BJCompLemma13Adj2U1W2
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`r` `Cone G`, `L = 2r + 2` shared-`i0` forced structure (Module #166):**
If two consecutive length-2 segments `(a1, u1, w1, i0)` and `(i0, u2, w2, b2)`
share the universal attachment `i0`, then `w1 ~ u2`, `u2 ~ b2`, and `w1 ~ a1` are
all forbidden, and **`u1 ~ w2` is forced unconditionally**. -/
theorem cone_L2r2_shared_i0_forced {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {a1 i0 b2 p : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_att : AttIdx G cyc H p)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hp_lo : 6 ≤ pos a1 p)
    (hp_hi : pos a1 p + 2 ≤ L)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2) :
    ¬ G.Adj (cyc (cPred i0)) (cyc (cSucc i0)) ∧
    G.Adj (cyc (cSucc a1)) (cyc (cPred b2)) ∧
    ¬ G.Adj (cyc (cSucc i0)) (cyc b2) ∧
    ¬ G.Adj (cyc (cPred i0)) (cyc a1) := by
  have hL8 : 8 ≤ L := by omega
  have hL6 : 6 ≤ L := by omega
  have hs_ne_i0 : cSucc p ≠ i0 := by
    intro he
    have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
      intro x hlt
      apply pos_cSucc_of_ne
      intro he2
      have hp := congrArg (pos a1) (congrArg cPred he2)
      rw [cPred_cSucc] at hp
      have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hmax.1.1 a1
      omega
    have hps := hsucc_lt p (by omega)
    rw [he, hp_i0] at hps
    omega
  have hi0_s : G.Adj (cyc i0) (cyc (cSucc p)) := huniv (cSucc p) hs_ne_i0
  have hno_w1u2 : ¬ G.Adj (cyc (cPred i0)) (cyc (cSucc i0)) :=
    fun hw1u2 => false_of_adj_len2_and_len1_edge hmax hconn hdisj hi0_att hp_att
      hL8 hp_i0 hp_b2 hp_lo hp_hi hw1u2 hi0_s
  have hcross := short_len_2r_add_2_cross_edge hmax hconn hdisj hHne (by omega)
    hshort hL2r2 hsingle htough hu1 hu2 hu_ne hw1 hw2 hw_ne
  have hu1w2 : G.Adj (cyc (cSucc a1)) (cyc (cPred b2)) :=
    hcross.resolve_right (fun h => hno_w1u2 h.symm)
  have hno_u2b2 : ¬ G.Adj (cyc (cSucc i0)) (cyc b2) :=
    fun h => false_of_adj_len2_u1w2_and_u2b2 hmax hconn hdisj hi0_att ha1_att
      hL6 hp_i0 (Or.inr ⟨by omega, hp_b2⟩) hu1w2 h
  have hno_w1a1 : ¬ G.Adj (cyc (cPred i0)) (cyc a1) :=
    fun h => false_of_adj_len2_u1w2_and_w1a1 hmax hconn hdisj hi0_att hb2_att
      hL6 hp_i0 (Or.inr ⟨by omega, hp_b2⟩) hu1w2 h
  exact ⟨hno_w1u2, hu1w2, hno_u2b2, hno_w1a1⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2Shared
