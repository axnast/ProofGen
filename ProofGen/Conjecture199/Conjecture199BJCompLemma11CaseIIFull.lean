import ProofGen.Conjecture199.Conjecture199BJCompLemma11CaseIIBase

/-!
# WOWII Conjecture 199 — Full Unconditional Lemma 11 Case II Closure (Module #173)

Eliminates **both** `hbase` AND `hx_gt_uc` from `BJCompLemma11CaseII`!

Given consecutive attachments `c, d, a` (`c ≠ a`, `4 ≤ fdist c d`) and a
maximal arc target `x` of `u_a = cyc (cSucc a)` in `C(c, w_d)`:
1. If `pos a x = pos a c + 1`, then `x = cSucc c`, so
   `hB : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc c))` **directly contradicts
   `no_arc_USucc_distinct`** (since `c ≠ a`)!
2. If `pos a c + 1 < pos a x`, then **`lemma11_caseII_of_x_gt_uc`**
   (Module #172) immediately yields **`False`**!

Thus **`lemma11_caseII_full`** closes **100% of Lemma 11 Case II**
unconditionally (and even derives `c ≠ a` automatically from `3 ≤ |AttSet|`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma11CaseIIFull

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma11
open ProofGen.Conjecture199.BJCompLemma11CaseI
open ProofGen.Conjecture199.BJCompLemma11CaseII
open ProofGen.Conjecture199.BJCompLemma11CaseIIBase
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Full unconditional Bigalke–Jung Lemma 11, Case II (Module #173):**
No `hbase` and no `hx_gt_uc` assumption required. -/
theorem lemma11_caseII_full {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcard3 : 3 ≤ (AttSet G cyc H).card)
    {a c d x : Fin L}
    (hcd : IsNextAtt G cyc H c d) (hda : IsNextAtt G cyc H d a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hx1 : pos a c < pos a x) (hx2 : pos a x < pos a (cPred d))
    (hfdist4 : 4 ≤ fdist c d)
    (hB : Arc G cyc H (cyc (cSucc a)) (cyc x))
    (hmax_x : ∀ t : Fin L, pos a c < pos a t → pos a t ≤ pos a d →
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc t)) → pos a t ≤ pos a x) :
    False := by
  by_cases hgt : pos a c + 1 < pos a x
  · exact lemma11_caseII_of_x_gt_uc hmax hconn hdisj hcd hda halpha hgt hx2 hfdist4 hB hmax_x
  · have hpos_x : pos a x = pos a c + 1 := by omega
    have hca : c ≠ a := (three_attachments_distinct hmax hconn hdisj hcard3 hcd hda).2.2
    have hpos_sc : pos a (cSucc c) = pos a c + 1 :=
      (pos_cSucc_att hmax hconn hdisj hda.att_b hcd.att_a).1
    have hx_eq : x = cSucc c := pos_injective a (by omega)
    exact no_arc_USucc_distinct hmax hconn hdisj hca.symm hda.att_b hcd.att_a
      (hx_eq ▸ hB)

end ProofGen.Conjecture199.BJCompLemma11CaseIIFull
