import ProofGen.Conjecture199.Conjecture199BJCompLemma7AShort
import ProofGen.Conjecture199.Conjecture199BJCompLemma8Closed
import ProofGen.Conjecture199.Conjecture199BJCompLemma8ClosedB

/-!
# WOWII Conjecture 199 — Unconditional `lemma8B` for ALL `fdist a b ≥ 4`, `fdist i jn = 2` (Module #246)

Generalizes **Modules #208 & #209** (`BJCompLemma8BClosed4`, `BJCompLemma8BClosed4B`)
from **`fdist a b = 4`** to **ALL `fdist a b ≥ 4`** whenever `fdist i jn = 2`!

Because `fdist i jn = 2` and `OnOpen i jn y0` force `y0 = cPred jn` (and `OnOpen i jn z0`
forces `z0 = cPred jn`), **Module #149** (`lemma7_a_of_y0_eq_w`) and its exact mirror
discharge `hno_att_a_adj` / `hno_att_a_arc` (and `hno_att_b_adj` / `hno_att_b_arc`) for
**ALL `fdist a b ≥ 4`**, **ALL `i ≠ a`**, with **ZERO `harc6` or `pos a b ≤ pos a i`
hypotheses**!

1. **`lemma8B_closed_false_all_fdist_ij2`**:
   Unconditional `lemma8B_closed_false` for **ALL `fdist a b ≥ 4`**, `fdist i jn = 2`.
2. **`lemma8B_closed_b_false_all_fdist_ij2`**:
   Exact right-endpoint (`cyc b`) mirror for **ALL `fdist a b ≥ 4`**, `fdist i jn = 2`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma8BClosedIJ2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma7AShort
open ProofGen.Conjecture199.BJCompLemma8Closed
open ProofGen.Conjecture199.BJCompLemma8ClosedB
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **UNCONDITIONAL `lemma8B_closed_false` for ALL `fdist a b ≥ 4`, `fdist i jn = 2` (Module #246):**
Zero `hno_att_a_adj`, zero `hno_att_a_arc`, zero `harc6`, zero `pos a b ≤ pos a i`! -/
theorem lemma8B_closed_false_all_fdist_ij2 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hHne : H.Nonempty)
    {a b i jn y0 z0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn)
    (hia : i ≠ a) (hjb : jn ≠ b) (hja : jn ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (hB2 : G.Adj (cyc (cPred b)) (cyc z0))
    (hy0 : OnOpen i jn y0) (hz0 : OnOpen i jn z0)
    (hfdist4 : 4 ≤ fdist a b)
    (hfij2 : fdist i jn = 2) :
    False := by
  have hno_arc : ∀ (s : Fin L), InInner a b s →
      ∀ B : Arc G cyc H (cyc s) (cyc a), False := fun s hs B => by
    have hx : InLeftOpenSeg a b s :=
      ⟨by have h1 := hs.2.1; change 2 ≤ fdist a s at h1; change 1 < fdist a s; omega,
       by have h2 := hs.2.2; change fdist a s + 2 ≤ fdist a b at h2; change fdist a s < fdist a b; omega⟩
    exact lemma7_a_fdist_ij2_closed hmax hconn hdisj hnext hnexti hia halpha hfij2 hx hy0
      (Arc.of_adj hB0) (Arc.of_adj hB1) B
  exact lemma8B_closed_false hmax hconn hdisj hHno hG hκ hr hcard_ne_one hHne
    hnext hnexti hia hjb hja halpha hB0 hB1 hB2 hy0 hz0 hfdist4
    (fun s hs hadj => hno_arc s hs (Arc.of_adj hadj))
    hno_arc

private lemma neg_cSucc_eq {L : ℕ} (hL : 3 ≤ L) (x : Fin L) : cSucc (-x) = -cPred x := by
  apply Fin.ext
  simp only [cSucc, cPred, Fin.val_neg']
  by_cases hx0 : x.val = 0
  · simp only [hx0, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    rw [show L - (L - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < L)]
  · by_cases hx1 : x.val = 1
    · simp only [hx1, Nat.mod_eq_of_lt (by omega : L - 1 < L),
        show 1 + L - 1 = L by omega, Nat.mod_self, Nat.sub_zero]
      rw [show L - 1 + 1 = L by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : L - x.val < L),
          Nat.mod_eq_of_lt (by omega : L - x.val + 1 < L),
          show x.val + L - 1 = (x.val - 1) + L by omega,
          Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x.val - 1 < L),
          Nat.mod_eq_of_lt (by omega : L - (x.val - 1) < L)]; omega

private lemma neg_cPred_eq {L : ℕ} (hL : 3 ≤ L) (x : Fin L) : cPred (-x) = -cSucc x := by
  have := congrArg Neg.neg (neg_cSucc_eq hL (-x))
  simpa [neg_neg] using this.symm

private lemma fdist_neg_eq {L : ℕ} (hL : 3 ≤ L) (x y : Fin L) : fdist (-x) (-y) = fdist y x := by
  rw [fdist, fdist, Fin.val_neg', Fin.val_neg']
  by_cases hx0 : x.val = 0
  · by_cases hy0 : y.val = 0
    · simp [hx0, hy0]
    · simp only [hx0, Nat.sub_zero, Nat.mod_self,
        Nat.mod_eq_of_lt (by omega : L - y.val < L)]; split_ifs <;> omega
  · by_cases hy0 : y.val = 0
    · simp only [hy0, Nat.sub_zero, Nat.mod_self,
        Nat.mod_eq_of_lt (by omega : L - x.val < L)]; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (by omega : L - x.val < L),
          Nat.mod_eq_of_lt (by omega : L - y.val < L)]; split_ifs <;> omega

private lemma isLongestCycle_neg {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) :
    IsLongestCycle G L (fun t => cyc (-t)) := by
  refine ⟨⟨hmax.1.1, fun x y h => neg_injective (hmax.1.2.1 h), fun t => ?_⟩, hmax.2⟩
  have hc : cSucc (-cSucc t) = -t := by rw [neg_cSucc_eq hmax.1.1, cPred_cSucc]
  exact (hc ▸ hmax.1.2.2 (-cSucc t)).symm

private lemma card_AttSet_neg {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V} :
    (AttSet G (fun t => cyc (-t)) H).card = (AttSet G cyc H).card := by
  classical
  have heq : AttSet G (fun t => cyc (-t)) H = (AttSet G cyc H).image Neg.neg := by
    ext t; simp only [mem_AttSet, Finset.mem_image, AttIdx]
    constructor
    · intro h; exact ⟨-t, by simpa [neg_neg] using h, by simp⟩
    · rintro ⟨x, hx, rfl⟩; simpa [neg_neg] using hx
  rw [heq, Finset.card_image_of_injective _ neg_injective]

private lemma isNextAtt_neg {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hL : 3 ≤ L) {a b : Fin L} (hnext : IsNextAtt G cyc H a b) :
    IsNextAtt G (fun t => cyc (-t)) H (-b) (-a) := by
  refine ⟨by simpa [AttIdx] using hnext.att_b,
          by simpa [AttIdx] using hnext.att_a,
          fun h => hnext.ne (neg_injective h).symm,
          fun k hk hne => ?_⟩
  have hk' : AttIdx G cyc H (-k) := by simpa [AttIdx] using hk
  have hne_bk : -k ≠ b := fun h => hne (by simpa using congrArg Neg.neg h)
  rw [← neg_neg k, fdist_neg_eq hL, fdist_neg_eq hL]
  by_cases hka : -k = a
  · rw [hka]
  · have hlt : fdist a b ≤ fdist a (-k) := hnext.min hk' hka
    have h1 : fdist b (-k) = fdist a (-k) - fdist a b :=
      fdist_eq_sub_of_pos_le a b (-k) hlt
    have h2 : fdist b (-k) + fdist (-k) b = L := fdist_add_fdist_eq (i := b) (j := -k) hne_bk.symm
    have h3 : fdist (-k) b < L := fdist_lt (-k) b
    have h4 : fdist b (-k) < L := fdist_lt b (-k)
    have h5 : fdist a b < L := fdist_lt a b
    have h6 : fdist a (-k) < L := fdist_lt a (-k)
    omega

/-- **UNCONDITIONAL right-endpoint mirror `lemma8B_closed_b_false` for ALL `fdist a b ≥ 4`, `fdist i jn = 2` (Module #246):**
Zero `hno_att_b_adj`, zero `hno_att_b_arc`, zero `harc6`! -/
theorem lemma8B_closed_b_false_all_fdist_ij2 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hHne : H.Nonempty)
    {a b i jn y0 z0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn)
    (hia : i ≠ a) (hjb : jn ≠ b) (hib : i ≠ b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (hB2 : G.Adj (cyc (cPred b)) (cyc z0))
    (hy0 : OnOpen i jn y0) (hz0 : OnOpen i jn z0)
    (hfdist4 : 4 ≤ fdist a b)
    (hfij2 : fdist i jn = 2) :
    False := by
  have hL : 3 ≤ L := hmax.1.1
  let cyc' : Fin L → V := fun t => cyc (-t)
  have hmax' := isLongestCycle_neg hmax
  have hnext' := isNextAtt_neg hL hnext
  have hnexti' := isNextAtt_neg hL hnexti
  have hcard' : (AttSet G cyc' H).card = r := by rw [card_AttSet_neg, hr]
  have hCmem_iff : ∀ z : V, Cmem cyc' z ↔ Cmem cyc z := fun z =>
    ⟨fun ⟨t, ht⟩ => ⟨-t, ht⟩, fun ⟨t, ht⟩ => ⟨-t, by simpa [cyc'] using ht⟩⟩
  have lift_arc : ∀ {u v : V}, Arc G cyc H u v → Arc G cyc' H u v := fun X =>
    { p := X.p, isPath := X.isPath,
      interior := fun z hz hzu hzv =>
        ⟨fun hc => (X.interior z hz hzu hzv).1 ((hCmem_iff z).mp hc),
         (X.interior z hz hzu hzv).2⟩ }
  have hno_arc : ∀ (s : Fin L), InInner a b s →
      ∀ B : Arc G cyc H (cyc s) (cyc b), False := fun s hs B => by
    have hfab_eq : fdist (-b) (-a) = fdist a b := fdist_neg_eq hL b a
    have hpos_s_eq : fdist (-b) (-s) = fdist s b := fdist_neg_eq hL b s
    have hsum_s : fdist a s + fdist s b = fdist a b := by
      have h2 := hs.2.2; change fdist a s + 2 ≤ fdist a b at h2
      have h1 : fdist s b = fdist a b - fdist a s :=
        fdist_eq_sub_of_pos_le a s b (by change fdist a s ≤ fdist a b; omega)
      omega
    have hx' : InLeftOpenSeg (-b) (-a) (-s) :=
      ⟨by change 1 < fdist (-b) (-s); rw [hpos_s_eq]
          have h2 := hs.2.2; change fdist a s + 2 ≤ fdist a b at h2; omega,
       by change fdist (-b) (-s) < fdist (-b) (-a); rw [hpos_s_eq, hfab_eq]
          have h1 := hs.2.1; change 2 ≤ fdist a s at h1; omega⟩
    have hfij' : fdist (-jn) (-i) = 2 := by rw [fdist_neg_eq hL, hfij2]
    have hz0' : OnOpen (-jn) (-i) (-z0) := by
      have h1 : fdist i z0 = 1 := by
        have ha : 1 ≤ fdist i z0 := hz0.1
        have hb : fdist i z0 < fdist i jn := hz0.2
        omega
      have h2 : fdist (-jn) (-z0) = fdist z0 jn := fdist_neg_eq hL jn z0
      have h3 : fdist z0 jn = 1 := by
        have hsub : fdist z0 jn = fdist i jn - fdist i z0 :=
          fdist_eq_sub_of_pos_le i z0 jn (by change fdist i z0 ≤ fdist i jn; omega)
        omega
      exact ⟨by change 1 ≤ fdist (-jn) (-z0); omega, by omega⟩
    have hB0' : Arc G cyc' H (cyc' (cSucc (-b))) (cyc' (cPred (-a))) := by
      have h1 : cyc' (cSucc (-b)) = cyc (cPred b) := by simp [cyc', neg_cSucc_eq hL]
      have h2 : cyc' (cPred (-a)) = cyc (cSucc a) := by simp [cyc', neg_cPred_eq hL]
      rw [h1, h2]; exact lift_arc (Arc.of_adj hB0.symm)
    have hB2' : Arc G cyc' H (cyc' (cSucc (-b))) (cyc' (-z0)) := by
      have h1 : cyc' (cSucc (-b)) = cyc (cPred b) := by simp [cyc', neg_cSucc_eq hL]
      have h2 : cyc' (-z0) = cyc z0 := by simp [cyc']
      rw [h1, h2]; exact lift_arc (Arc.of_adj hB2)
    have hB' : Arc G cyc' H (cyc' (-s)) (cyc' (-b)) := by
      simpa [cyc'] using lift_arc B
    exact lemma7_a_fdist_ij2_closed hmax' hconn (fun x hx t => hdisj x hx (-t))
      hnext' hnexti' (fun h => hjb (neg_injective h))
      (by rwa [card_AttSet_neg]) hfij' hx' hz0' hB0' hB2' hB'
  exact lemma8B_closed_b_false hmax hconn hdisj hHno hG hκ hr hcard_ne_one hHne
    hnext hnexti hia hib hjb halpha hB0 hB1 hB2 hy0 hz0 hfdist4
    (fun s hs hadj => hno_arc s hs (Arc.of_adj hadj))
    hno_arc

end ProofGen.Conjecture199.BJCompLemma8BClosedIJ2
