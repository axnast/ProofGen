import ProofGen.Conjecture199.Conjecture199BJCompLemma7AXw1

/-!
# WOWII Conjecture 199 — Bigalke–Jung Lemma 7, `v_1 = cyc a`: Full Short-Segment Closure (Module #207)

Combines **Module #149** (`lemma7_a_of_y0_eq_w`, `lemma7_a_of_lemma6_arc`),
**Module #205** (`lemma7_a_adj_cycle_kill_gen`), and **Module #206**
(`lemma7_a_xw1_cycle_kill_gen`, `lemma7_a_fdist4_closed_gen`) into a **complete,
unconditional closure of Bigalke–Jung Lemma 7 (`v_1 = cyc a` half)** whenever
`fdist a b ≤ 4` and `fdist i jn ≤ 3` (`pos a b ≤ pos a i`):

- `fdist i jn = 2` ⇒ `y0 = cPred jn` ⇒ Module #149!
- `fdist i jn = 3`, `pos i y0 = 2` ⇒ `y0 = cPred jn` ⇒ Module #149!
- `fdist i jn = 3`, `pos i y0 = 1` ⇒ `cSucc y0 = cPred jn` ⇒
  - `fdist a b = 3` ⇒ `x = cPred b` ⇒ Module #206!
  - `fdist a b = 4` ⇒ `pos a x ∈ {2, 3}` ⇒ Module #205 + #206!

Also handles `fdist a b = 2` vacuously (`InLeftOpenSeg a b x` is empty!).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma7AShort

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma7A
open ProofGen.Conjecture199.BJCompLemma7ABGen
open ProofGen.Conjecture199.BJCompLemma7AXw1
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Full `v_1 = cyc a` half of Lemma 7 for `fdist a b ≤ 4` and `fdist i jn ≤ 3` (Module #207):**
Discharges ALL `x ∈ InLeftOpenSeg a b` and ALL `y0 ∈ OnOpen i jn` when `pos a b ≤ pos a i`
and `harc6 : G.Adj (cyc (cPred jn)) (cyc (cSucc l))` (for `l ≠ a`, or `l = a` via #149). -/
theorem lemma7_a_short_closed_gen {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ z ∈ H, ∀ k : Fin L, z ≠ cyc k)
    {a b i jn l x y0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn)
    (hl_att : AttIdx G cyc H l)
    (hbi : pos a b ≤ pos a i)
    (hia : i ≠ a) (hja : jn ≠ a)
    (hpos_il : pos a i < pos a l)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfab : fdist a b ≤ 4)
    (hfij : fdist i jn ≤ 3)
    (hx : InLeftOpenSeg a b x)
    (hy0 : OnOpen i jn y0)
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (harc6 : G.Adj (cyc (cPred jn)) (cyc (cSucc l)))
    (hB : G.Adj (cyc x) (cyc a)) :
    False := by
  have hL : 3 ≤ L := hmax.1.1
  have hge_ij : 2 ≤ fdist i jn := hnexti.fdist_ge_two hmax hconn hdisj
  have hge_ab : 2 ≤ fdist a b := hnext.fdist_ge_two hmax hconn hdisj
  -- Case 1: `y0 = cPred jn` → Module #149 (`lemma7_a_of_y0_eq_w`)
  by_cases hy0w : y0 = cPred jn
  · exact lemma7_a_of_y0_eq_w hmax hconn hdisj hnext hnexti hia halpha
      (Arc.of_adj hB0) (Arc.of_adj hB1) hy0w (Arc.of_adj hB) hx rfl
  -- Case 2: `l = a` → Module #149 (`lemma7_a_of_lemma6_arc`)
  by_cases hla : l = a
  · exact lemma7_a_of_lemma6_arc hmax hconn hdisj hnext hnexti hia halpha
      (Arc.of_adj hB0) (Arc.of_adj (hla ▸ harc6)) (Arc.of_adj hB) hx rfl
  -- Otherwise `y0 ≠ cPred jn`, so `fdist i jn = 3` and `cSucc y0 = cPred jn`!
  have hy0_pos_ge1 : 1 ≤ fdist i y0 := hy0.1
  have hy0_pos_lt : fdist i y0 < fdist i jn := hy0.2
  have hpred_eq : fdist i (cPred jn) = fdist i jn - 1 := pos_cPred_of_ne (base := i) hnexti.ne
  have hfi_y0_ne : fdist i y0 ≠ fdist i (cPred jn) := fun he => hy0w (pos_injective i he)
  have hfij3 : fdist i jn = 3 := by omega
  have hy0_1 : fdist i y0 = 1 := by omega
  have hy0_eq : cSucc y0 = cPred jn := by
    apply pos_injective i
    have hne : cSucc y0 ≠ i := fun he => by
      have : y0 = cPred i := by rw [← cPred_cSucc y0, he]
      have hp := congrArg (pos i) this
      rw [BJCompLemma5.pos_cPred_self hL i] at hp
      have := fdist_lt i jn
      change fdist i y0 = L - 1 at hp; omega
    have hsucc := pos_cSucc_of_ne (base := i) (a := y0) hne
    change pos i (cPred jn) = fdist i jn - 1 at hpred_eq
    change pos i y0 = 1 at hy0_1
    rw [hsucc]; omega
  -- Extract bounds on `pos a x` from `InLeftOpenSeg a b x`
  have hx_lo : 2 ≤ pos a x := by
    have h1 := hx.1
    change 1 < fdist a x at h1; exact h1
  have hx_hi : pos a x ≤ fdist a b - 1 := by
    have h2 := hx.2
    change pos a x < fdist a b at h2; omega
  have hfab_ge3 : 3 ≤ fdist a b := by omega
  by_cases hfab3 : fdist a b = 3
  · have hxw1 : x = cPred b := pos_injective a (by
      rw [pos_cPred_of_ne (base := a) (a := b) hnext.ne]
      change pos a x = fdist a b - 1; omega)
    exact lemma7_a_xw1_cycle_kill_gen hmax hconn hdisj hnext hnexti hl_att hbi hia hja hla
      hpos_il (by omega) hy0_eq hB1 harc6 (hxw1 ▸ hB)
  · have hfab4 : fdist a b = 4 := by omega
    exact lemma7_a_fdist4_closed_gen hmax hconn hdisj hnext hnexti hl_att hbi hia hja hla
      hpos_il hfab4 hx_lo (by omega) hy0_eq hB0 hB1 harc6 hB

/-- **Zero-`harc6`-assumption corollary for `fdist a b ≤ 4`, `fdist i jn = 2` (Module #207):**
No `harc6` or `l` needed at all — `OnOpen i jn y0` forces `y0 = cPred jn`! -/
theorem lemma7_a_fdist_ij2_closed {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ z ∈ H, ∀ k : Fin L, z ≠ cyc k)
    {a b i jn x y0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn)
    (hia : i ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfij2 : fdist i jn = 2)
    (hx : InLeftOpenSeg a b x)
    (hy0 : OnOpen i jn y0)
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (B1 : Arc G cyc H (cyc (cSucc a)) (cyc y0))
    (B : Arc G cyc H (cyc x) (cyc a)) :
    False := by
  have hy0w : y0 = cPred jn := by
    apply pos_injective i
    have hpred_eq : fdist i (cPred jn) = fdist i jn - 1 := pos_cPred_of_ne (base := i) hnexti.ne
    have h1 := hy0.1; have h2 := hy0.2
    change fdist i y0 = fdist i (cPred jn); omega
  exact lemma7_a_of_y0_eq_w hmax hconn hdisj hnext hnexti hia halpha B0 B1 hy0w B hx rfl

end ProofGen.Conjecture199.BJCompLemma7AShort
