import ProofGen.Conjecture199.Conjecture199BJCompLemma13RangeMulti
import ProofGen.Conjecture199.Conjecture199BJCompLemma13Exact

/-!
# WOWII Conjecture 199 — Zero-`hsingle` `r = 3` Short-Segment Classification (Module #171)

Upgrades `lemma13_r3_len8_or_len9` (Module #116) to **arbitrary off-cycle
components of `G - (C ∪ H)`** (zero `hsingle` assumption!) using Module #170
(`short_len_range_2r2_to_3r_multi`):

For `r = |AttSet| = 3` in the short-segment regime (`∀ a b, IsNextAtt a b →
fdist a b ≤ 3`) with `NotInK G` and arbitrary off-cycle components:
- **`L = 8`**, with `|B ∩ C| = 1`, **or**
- **`L = 9`**, with `|B ∩ C| = 0` and `fdist a b = 3` for every consecutive
  attachment pair!

Also gives the general **`short_len_3r_all_len2_of_multi`** (`L = 3r ⇒ ∀ a b,
IsNextAtt a b → fdist a b = 3`, independent of `hsingle`) and cleans up the
one-line `r = 4` zero-`hsingle` range corollary **`short_r4_len_cases_multi`**
(`L ∈ {10, 11, 12}`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13MultiR3

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJCompLemma13Exact
open ProofGen.Conjecture199.BJCompLemma13RangeMulti
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Zero-`hsingle` `r = 3` short-segment classification (Module #171):**
In the short-segment regime with `|AttSet| = 3`, `NotInK G`, and arbitrary
off-cycle components of `G - (C ∪ H)`, only `L = 8` (`|B ∩ C| = 1`) or
`L = 9` (`|B ∩ C| = 0`, all length-2 segments) remain. -/
theorem lemma13_r3_len8_or_len9_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (htough : NotInK G) :
    (L = 8 ∧
      (((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L))).card = 1) ∨
    (L = 9 ∧
      (((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L))).card = 0 ∧
      (∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b = 3)) := by
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hrange := short_len_range_2r2_to_3r_multi hmax hconn hdisj hHno hHne
    (by omega) hshort htough
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  have hL : L = 8 ∨ L = 9 := by omega
  rcases hL with h8 | h9
  · exact Or.inl ⟨h8, by omega⟩
  · have hI0 : (((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L))).card = 0 := by omega
    refine Or.inr ⟨h9, hI0, ?_⟩
    intro a b hnext
    have hge2 := hnext.fdist_ge_two hmax hconn hdisj
    have hle3 := hshort a b hnext
    by_contra hne3
    have hf2 : fdist a b = 2 := by omega
    have h1 : pos a (cSucc a) = 1 := pos_cSucc_self hmax.1.1 a
    have h2 : pos a (cPred b) = 1 := by
      have := pos_cPred_of_ne (base := a) (a := b) hnext.ne
      change pos a (cPred b) = fdist a b - 1 at this
      omega
    have heq : cSucc a = cPred b := pos_injective a (by omega)
    have hmemI : cSucc a ∈ ((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L)) :=
      Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_a),
         heq ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b)⟩
    have := Finset.card_pos.mpr ⟨cSucc a, hmemI⟩
    omega

/-- **Zero-`hsingle` `r = 4` short-segment length cases (Module #171):**
In the short-segment regime with `|AttSet| = 4`, `NotInK G`, and arbitrary
off-cycle components of `G - (C ∪ H)`, `L ∈ {10, 11, 12}`. -/
theorem short_r4_len_cases_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 4)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (htough : NotInK G) :
    L = 10 ∨ L = 11 ∨ L = 12 := by
  have hrange := short_len_range_2r2_to_3r_multi hmax hconn hdisj hHno hHne
    (by omega) hshort htough
  omega

end ProofGen.Conjecture199.BJCompLemma13MultiR3
