import ProofGen.Conjecture199.Conjecture199BJCompLemma8BClosed4
import ProofGen.Conjecture199.Conjecture199BJCompLemma8ClosedB

/-!
# WOWII Conjecture 199 — Unconditional `lemma8B` Right-Endpoint Mirror (`fdist = 4`, `ij ≤ 3`) (Module #209)

Exact right-endpoint (`cyc b`) mirror of **Module #208** (`BJCompLemma8BClosed4`)
via cycle reversal `cyc' t := cyc (-t)`, discharging **BOTH** `hno_att_b_adj` AND
`hno_att_b_arc` in Module #156 (`lemma8B_closed_b_false`) **unconditionally** when
`fdist a b = 4`, `fdist i jn ≤ 3`, and `pos a i < pos a b` (Wait: in reversed
orientation, `pos (-b) (-a) ≤ pos (-b) (-jn)` means `jn` is before `a` on `C`!):

1. **`lemma8B_closed_b_false_fdist4_short`**:
   **Unconditional** `lemma8B_closed_b_false` for `fdist a b = 4`, `fdist i jn ≤ 3`,
   and `pos (-b) (-a) ≤ pos (-b) (-jn)` — ZERO `hno_att_b_adj` / `hno_att_b_arc` hypotheses!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma8BClosed4B

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma8BClosed4
open ProofGen.Conjecture199.BJCompLemma8ClosedB
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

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
    · intro h; exact ⟨-t, by simpa [neg_neg] using h, neg_neg t⟩
    · rintro ⟨s, hs, rfl⟩; simpa [neg_neg] using hs
  rw [heq, Finset.card_image_of_injective _ neg_injective]

private lemma isNextAtt_neg {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hL : 3 ≤ L) {a b : Fin L} (h : IsNextAtt G cyc H a b) :
    IsNextAtt G (fun t => cyc (-t)) H (-b) (-a) := by
  refine ⟨?_, ?_, fun he => h.ne (neg_injective he).symm, fun c hc hcne => ?_⟩
  · obtain ⟨x, hx, hxa⟩ := h.att_b; exact ⟨x, hx, by simpa [neg_neg] using hxa⟩
  · obtain ⟨x, hx, hxa⟩ := h.att_a; exact ⟨x, hx, by simpa [neg_neg] using hxa⟩
  · have hc' : AttIdx G cyc H (-c) := by obtain ⟨x, hx, hxc⟩ := hc; exact ⟨x, hx, hxc⟩
    have hc_ne_b : -c ≠ b := fun he => hcne (by rw [← neg_neg c, he])
    by_cases hca : -c = a
    · have hc_eq : c = -a := by rw [← neg_neg c, hca]
      rw [hc_eq]
    · have hle : fdist a b ≤ fdist a (-c) := h.min hc' hca
      have hfd1 : fdist (-b) (-a) = fdist a b := fdist_neg_eq hL b a
      have hfd2 : fdist (-b) c = fdist (-c) b := by
        simpa [neg_neg] using fdist_neg_eq hL b (-c)
      rw [hfd1, hfd2]
      by_contra hlt; push Not at hlt
      have hpos_c_lt_b : pos a (-c) < pos a b := by
        by_contra hge; push Not at hge
        have hgt : pos a b < pos a (-c) := by
          have hne_cb : pos a (-c) ≠ pos a b := fun he => hc_ne_b (pos_injective a he)
          omega
        have hwrap := fdist_eq_wrap_of_pos_gt a (-c) b hgt
        have hlt_b : pos a b < L := fdist_lt a b
        have hlt_c : pos a (-c) < L := fdist_lt a (-c)
        change fdist (-c) b < pos a b at hlt
        omega
      have : fdist a (-c) < fdist a b := hpos_c_lt_b
      omega

/-- **UNCONDITIONAL `lemma8B_closed_b_false` for `fdist a b = 4`, `fdist i jn ≤ 3` (Module #209):**
Right-endpoint mirror of Module #208 via cycle reversal — ZERO `hno_att_b_adj`
and ZERO `hno_att_b_arc` hypotheses! -/
theorem lemma8B_closed_b_false_fdist4_short {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hHne : H.Nonempty)
    {a b i jn l y0 z0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn)
    (hl_att : AttIdx G cyc H l)
    (hbi : pos (-b) (-a) ≤ pos (-b) (-jn))
    (hia : i ≠ a) (hib : i ≠ b) (hjb : jn ≠ b) (hja : jn ≠ a)
    (hpos_il : pos (-b) (-jn) < pos (-b) (-l))
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (hB2 : G.Adj (cyc (cPred b)) (cyc z0))
    (harc6 : G.Adj (cyc (cSucc i)) (cyc (cPred l)))
    (hy0 : OnOpen i jn y0) (hz0 : OnOpen i jn z0)
    (hfab4 : fdist a b = 4)
    (hfij : fdist i jn ≤ 3) :
    False := by
  let cyc' : Fin L → V := fun t => cyc (-t)
  have hL : 3 ≤ L := hmax.1.1
  have hcard : (AttSet G cyc' H).card = (AttSet G cyc H).card := card_AttSet_neg
  have hnext' : IsNextAtt G cyc' H (-b) (-a) := isNextAtt_neg hL hnext
  have hnexti' : IsNextAtt G cyc' H (-jn) (-i) := isNextAtt_neg hL hnexti
  have hOnOpen_neg : ∀ {u v w : Fin L}, u ≠ v → OnOpen u v w → OnOpen (-v) (-u) (-w) := by
    intro u v w huv hw
    have hw_ne_u : w ≠ u := fun he => by
      have h1 := hw.1; rw [he, fdist_eq_zero_iff.mpr rfl] at h1; omega
    have hw_ne_v : w ≠ v := fun he => by
      have h2 := hw.2; rw [he] at h2; omega
    have hs1 := fdist_add_fdist_eq (i := u) (j := w) (Ne.symm hw_ne_u)
    have hs2 := fdist_add_fdist_eq (i := u) (j := v) huv
    have h1 : fdist (-v) (-w) = fdist w v := fdist_neg_eq hL v w
    have h2 : fdist (-v) (-u) = fdist u v := fdist_neg_eq hL v u
    have hfd_wv : fdist w v = fdist u v - fdist u w := by
      have := fdist_eq_sub_of_pos_le u w v (le_of_lt hw.2)
      exact this
    have hlo : 1 ≤ fdist u w := hw.1
    have hhi : fdist u w < fdist u v := hw.2
    exact ⟨by change 1 ≤ fdist (-v) (-w); rw [h1, hfd_wv]; omega,
           by change fdist (-v) (-w) < fdist (-v) (-u); rw [h1, h2, hfd_wv]; omega⟩
  exact lemma8B_closed_false_fdist4_short (cyc := cyc')
    (isLongestCycle_neg hmax) hconn
    (fun x hx t => hdisj x hx (-t))
    (fun x hx z hz h => by
      obtain ⟨t, ht⟩ := hHno x hx z hz h
      exact ⟨-t, by simpa [cyc', neg_neg] using ht⟩)
    hG hκ (by rw [hcard, hr]) (by rw [hcard]; exact hcard_ne_one) hHne
    hnext' hnexti'
    (by obtain ⟨x, hx, hxl⟩ := hl_att; exact ⟨x, hx, by simpa [cyc', neg_neg] using hxl⟩)
    hbi
    (fun he => hjb (neg_injective he))
    (fun he => hia (neg_injective he))
    (fun he => hib (neg_injective he))
    hpos_il
    (hcard ▸ halpha)
    (by simpa [cyc', neg_cSucc_eq hL, neg_cPred_eq hL, neg_neg] using hB0.symm)
    (by simpa [cyc', neg_cSucc_eq hL, neg_neg] using hB2)
    (by simpa [cyc', neg_cPred_eq hL, neg_neg] using hB1)
    (by simpa [cyc', neg_cPred_eq hL, neg_cSucc_eq hL, neg_neg] using harc6)
    (hOnOpen_neg hnexti.ne hz0)
    (hOnOpen_neg hnexti.ne hy0)
    (by rw [fdist_neg_eq hL]; exact hfab4)
    (by rw [fdist_neg_eq hL]; exact hfij)

end ProofGen.Conjecture199.BJCompLemma8BClosed4B
