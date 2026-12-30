import ProofGen.Conjecture199.Conjecture199BJCompLemma11CaseIIFull

/-!
# WOWII Conjecture 199 — Unified Bigalke–Jung Lemma 11 (Case I + Case II, Module #174)

Unifies `lemma11_caseI` (from `Conjecture199BJCompLemma11CaseI.lean`) and
`lemma11_caseII_full` (Module #173):

1. **`lemma11_caseI_full`**:
   Eliminates `hfdist : 2 ≤ fdist e y` from `lemma11_caseI`!
   If `fdist e y = 1`, then `y = cSucc e`, so
   `B0 : Arc G cyc H (cyc (cSucc d)) (cyc (cSucc e))` contradicts
   `no_arc_USucc_distinct` (since `e ≠ d`).
2. **`lemma11_no_arc_ua_to_d`**:
   Given an arc `B0 : u_d → y` with `y ∈ C(e, f)` (`e ≠ d`) maximal in `C(e, f)`,
   there is **NO arc `u_a → d`**.
3. **`lemma11_no_arc_ua_to_open_wd`**:
   In Case II (`3 ≤ |AttSet|`, consecutive `c, d, a` with `4 ≤ fdist c d`),
   there is **NO arc `u_a → x`** for any `x` in `C(c, w_d)` that is maximal
   among arc targets of `u_a` in `C(c, d]` (zero `hbase`, zero `hx_gt_uc`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma11Full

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
open ProofGen.Conjecture199.BJCompLemma11CaseIIFull
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Full Bigalke–Jung Lemma 11, Case I (Module #174):**
Eliminates `hfdist : 2 ≤ fdist e y` via `no_arc_USucc_distinct`. -/
theorem lemma11_caseI_full {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a d e f y : Fin L}
    (hda : IsNextAtt G cyc H d a) (hef : IsNextAtt G cyc H e f) (hed : e ≠ d)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy : OnOpen e f y)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc d))
    (B0 : Arc G cyc H (cyc (cSucc d)) (cyc y))
    (hmax_y : ∀ t : Fin L, OnOpen e f t →
      Nonempty (Arc G cyc H (cyc (cSucc d)) (cyc t)) → fdist e t ≤ fdist e y) :
    False := by
  have hfdist : 2 ≤ fdist e y := by
    have hpos : 0 < fdist e y := hy.1
    by_contra hlt
    have hf1 : fdist e y = 1 := by omega
    have hse : pos e (cSucc e) = 1 := pos_cSucc_self hmax.1.1 e
    have hy_eq : y = cSucc e := pos_injective e (by change fdist e y = pos e (cSucc e); omega)
    exact no_arc_USucc_distinct hmax hconn hdisj hed.symm hda.att_a hef.att_a
      (hy_eq ▸ B0)
  exact lemma11_caseI hmax hconn hdisj hda hef hed halpha hy hfdist B B0 hmax_y

/-- **Bigalke–Jung Lemma 11, Case I (no arc `u_a → d`, Module #174).** -/
theorem lemma11_no_arc_ua_to_d {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a d e f y : Fin L}
    (hda : IsNextAtt G cyc H d a) (hef : IsNextAtt G cyc H e f) (hed : e ≠ d)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy : OnOpen e f y)
    (B0 : Arc G cyc H (cyc (cSucc d)) (cyc y))
    (hmax_y : ∀ t : Fin L, OnOpen e f t →
      Nonempty (Arc G cyc H (cyc (cSucc d)) (cyc t)) → fdist e t ≤ fdist e y) :
    ¬ Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc d)) :=
  fun ⟨B⟩ => lemma11_caseI_full hmax hconn hdisj hda hef hed halpha hy B B0 hmax_y

/-- **Bigalke–Jung Lemma 11, Case II (no maximal arc `u_a → x` in `C(c, w_d)`, Module #174).** -/
theorem lemma11_no_arc_ua_to_open_wd {G : SimpleGraph V} {L : ℕ}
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
    (hmax_x : ∀ t : Fin L, pos a c < pos a t → pos a t ≤ pos a d →
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc t)) → pos a t ≤ pos a x) :
    ¬ Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc x)) :=
  fun ⟨hB⟩ => lemma11_caseII_full hmax hconn hdisj hcard3 hcd hda halpha
    hx1 hx2 hfdist4 hB hmax_x

end ProofGen.Conjecture199.BJCompLemma11Full
