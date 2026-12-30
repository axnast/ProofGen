import ProofGen.Conjecture199.Conjecture199BJLemmaVConeAllLen2Off
import ProofGen.Conjecture199.Conjecture199BJCompArcCompUW

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 3r`: Off-Cycle Component Structure (Module #220)

Combines **Module #217** (`cone_all_len2_off_forces_cross_arc`) and
**Module #216** (`walk_off_same_U_nbr`, `walk_off_same_W_nbr`) to prove that in
`Cone G`, `L = 3r` (all segments length 2), **ALL `r ≥ 3`**, with **ZERO `hsingle`
assumption**, **EVERY connected component of `G - (C ∪ H)`** attaches to a single
fixed pair `(cyc (cSucc a), cyc (cPred b))` of distinct non-`i0` length-2 segments:

- `cone_all_len2_walk_same_UW_pair`:
  For any walk `p : G.Walk y1 y2` avoiding `C ∪ H`, there exist distinct non-`i0`
  length-2 segments `(a, c)` and `(c', b)` (`a ≠ i0`, `b ≠ i0`, `a ≠ c'`) such that
  **both** `y1` and `y2` are adjacent to `cyc (cSucc a)` and `cyc (cPred b)`,
  `cyc (cSucc a)` is the **unique** `USucc` neighbor of `y2`, `cyc (cPred b)` is
  the **unique** `WPred` neighbor of `y2`, and `Nonempty (Arc (cSucc a) → (cPred b))`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeAllLen2OffComp

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompArcIndep
open ProofGen.Conjecture199.BJCompArcCompUW
open ProofGen.Conjecture199.BJLemmaVConeAllLen2Off
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 3r`:**
Along any walk `p : G.Walk y1 y2` avoiding `C ∪ H`, both endpoints share the
exact same unique `USucc` neighbor `cyc (cSucc a)` and exact same unique `WPred`
neighbor `cyc (cPred b)` from two distinct non-`i0` length-2 segments
(Module #220). -/
theorem cone_all_len2_walk_same_UW_pair {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {i0 a1 alast : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hall3 : ∀ a c : Fin L, IsNextAtt G cyc H a c → fdist a c = 3)
    {y1 y2 : V} (p : G.Walk y1 y2)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H) :
    ∃ a b c c' : Fin L,
      IsNextAtt G cyc H a c ∧ IsNextAtt G cyc H c' b ∧
      a ≠ i0 ∧ b ≠ i0 ∧ a ≠ c' ∧
      G.Adj y1 (cyc (cSucc a)) ∧ G.Adj y1 (cyc (cPred b)) ∧
      G.Adj y2 (cyc (cSucc a)) ∧ G.Adj y2 (cyc (cPred b)) ∧
      (∀ u ∈ USucc G cyc H, G.Adj y2 u → u = cyc (cSucc a)) ∧
      (∀ w ∈ WPred G cyc H, G.Adj y2 w → w = cyc (cPred b)) ∧
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc (cPred b))) := by
  have hy1 := hoff y1 (Walk.start_mem_support p)
  have hy2 := hoff y2 (Walk.end_mem_support p)
  obtain ⟨a, b, c, c', hnext_ac, hnext_cb, ha_ne, hb_ne, ha_ne_c', h1u, h1w, harc⟩ :=
    cone_all_len2_off_forces_cross_arc hmax hconn hdisj hHno hHne hr3 halpha
      huniv hi0_next hlast_next hall3 hy1.1 hy1.2
  have huU : cyc (cSucc a) ∈ USucc G cyc H := mem_USucc.mpr ⟨a, hnext_ac.att_a, rfl⟩
  have hwW : cyc (cPred b) ∈ WPred G cyc H := mem_WPred.mpr ⟨b, hnext_cb.att_b, rfl⟩
  obtain ⟨u2, ⟨hu2U, hy2u⟩, huniqU2⟩ :=
    off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hy2.1 hy2.2
  obtain ⟨w2, ⟨hw2W, hy2w⟩, huniqW2⟩ :=
    off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha hy2.1 hy2.2
  have heu : cyc (cSucc a) = u2 :=
    walk_off_same_U_nbr hmax hconn hdisj hHno hHne halpha p hoff huU hu2U h1u hy2u
  have hew : cyc (cPred b) = w2 :=
    walk_off_same_W_nbr hmax hconn hdisj hHno hHne halpha p hoff hwW hw2W h1w hy2w
  refine ⟨a, b, c, c', hnext_ac, hnext_cb, ha_ne, hb_ne, ha_ne_c', h1u, h1w,
    heu.symm ▸ hy2u, hew.symm ▸ hy2w,
    fun u hu hyu => (huniqU2 u ⟨hu, hyu⟩).trans heu.symm,
    fun w hw hyw => (huniqW2 w ⟨hw, hyw⟩).trans hew.symm,
    harc⟩

end ProofGen.Conjecture199.BJLemmaVConeAllLen2OffComp
