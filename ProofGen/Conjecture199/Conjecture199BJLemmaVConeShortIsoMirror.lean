import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortIsoMulti

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL Short-Segment `L` (`fdist ≤ 3`): Mirror `w_last` Isolation (Module #204)

Exact mirror of **Module #203** (`BJLemmaVConeShortIsoMulti`) under `cyc' t := cyc (-t)`:
for **ALL `r ≥ 3`**, **ALL `L ∈ [2r + 2, 3r]`**, arbitrary off-cycle components of
`G - (C ∪ H)`, **ZERO `hsingle` assumption**:

Whenever the last segment ending at `i0` has length 2 (`fdist alast i0 = 3`):
1. **`cone_short_segLast_wlast_no_off_nbr`**: `cyc (cPred i0)` has **NO off-cycle neighbor** `y ∉ C ∪ H`!
2. **`cone_short_segLast_wlast_nbrs_multi`**: EVERY neighbor of `cyc (cPred i0)` lies in
   `insert (cyc (cPred (cPred i0))) (Vatt G cyc H)`!

Combined with Module #203, this also gives:
3. **`cone_both_neighbors_isolated_all_len2_multi`**: zero-`hsingle` upgrade of Module #129
   (`cone_both_neighbors_isolated_all_len2`) for ALL `r ≥ 3`, `L = 3r`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeShortIsoMirror

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMulti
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
    · have : c = -a := by rw [← neg_neg c, hca]
      rw [this]
    · have hle : fdist a b ≤ fdist a (-c) := h.min hc' hca
      have hfd1 : fdist (-b) (-a) = fdist a b := fdist_neg_eq hL b a
      have hfd2 : fdist (-b) c = fdist (-c) b := by
        simpa [neg_neg] using fdist_neg_eq hL b (-c)
      have hsum1 := fdist_add_fdist_eq (i := -c) (j := b) hc_ne_b
      have hsum2 := fdist_add_fdist_eq (i := a) (j := b) h.ne
      have hsum3 := fdist_add_fdist_eq (i := a) (j := -c) (Ne.symm hca)
      -- Use minimality directly via `fdist (-c) b ≤ fdist a b`? No, check: `fdist a (-c) + fdist (-c) b = fdist a b` if `-c` is between `a` and `b`!
      rw [hfd1, hfd2]
      by_contra hlt; push Not at hlt
      have hfd_cb_lt : fdist (-c) b < fdist a b := hlt
      have hpos_c_lt_b : pos a (-c) < pos a b := by
        by_contra hge; push Not at hge
        have hgt : pos a b < pos a (-c) := by
          have hne_cb : pos a (-c) ≠ pos a b := fun he => hc_ne_b (pos_injective a he)
          omega
        have hwrap := fdist_eq_wrap_of_pos_gt a (-c) b hgt
        have hlt_b : pos a b < L := fdist_lt a b
        have hlt_c : pos a (-c) < L := fdist_lt a (-c)
        have hpos_b_def : fdist a b = pos a b := rfl
        have : L - pos a (-c) + pos a b ≥ fdist a b := by
          -- Wait: since `hpos_c_lt_b` is false, `pos a b < pos a (-c) < L`, so `fdist (-c) b = L - pos a (-c) + pos a b > pos a b`!
          omega
        omega
      have : fdist a (-c) < fdist a b := hpos_c_lt_b
      omega

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL short-segment `L` (`fdist ≤ 3`) mirror:**
Whenever `i0` ends a length-2 segment (`fdist alast i0 = 3`),
`cyc (cPred i0)` has **NO off-cycle neighbor** `y ∉ C ∪ H` (Module #204)! -/
theorem cone_short_segLast_wlast_no_off_nbr {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    {alast i0 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hsegLast : fdist alast i0 = 3)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    ¬ G.Adj (cyc (cPred i0)) y := by
  let cyc' : Fin L → V := fun t => cyc (-t)
  have hL : 3 ≤ L := hmax.1.1
  have hcard : (AttSet G cyc' H).card = (AttSet G cyc H).card := card_AttSet_neg
  have hshort' : ∀ x y : Fin L, IsNextAtt G cyc' H x y → fdist x y ≤ 3 := by
    intro x y hxy
    have hback := isNextAtt_neg hL hxy
    have : IsNextAtt G cyc H (-y) (-x) := by
      simpa [cyc', neg_neg] using hback
    have := hshort (-y) (-x) this
    rwa [fdist_neg_eq hL y x] at this
  have hyC' : ¬ Cmem cyc' y := fun ⟨t, ht⟩ => hyC ⟨-t, ht⟩
  intro hadj
  exact cone_short_seg0_u0_no_off_nbr (isLongestCycle_neg hmax) hconn
    (fun x hx t => hdisj x hx (-t))
    (fun x hx z hz h => by obtain ⟨t, ht⟩ := hHno x hx z hz h; exact ⟨-t, by simpa [cyc', neg_neg] using ht⟩)
    hHne (hcard ▸ hr3) (hcard ▸ halpha) hshort'
    (fun t ht => by simpa [cyc', neg_neg] using huniv (-t) (fun he => ht (by rw [← neg_neg t, he])))
    (isNextAtt_neg hL hlast_next)
    (by rw [fdist_neg_eq hL]; exact hsegLast)
    hyC' hyH
    (by simpa [cyc', neg_cSucc_eq hL, neg_neg] using hadj)

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL short-segment `L` (`fdist ≤ 3`) mirror:**
Whenever `i0` ends a length-2 segment (`fdist alast i0 = 3`), every neighbor of
`cyc (cPred i0)` lies in `insert (cyc (cPred (cPred i0))) (Vatt G cyc H)` (Module #204)! -/
theorem cone_short_segLast_wlast_nbrs_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    {alast i0 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hsegLast : fdist alast i0 = 3)
    {y : V} (hadj : G.Adj (cyc (cPred i0)) y) :
    y = cyc (cPred (cPred i0)) ∨ y ∈ Vatt G cyc H := by
  let cyc' : Fin L → V := fun t => cyc (-t)
  have hL : 3 ≤ L := hmax.1.1
  have hcard : (AttSet G cyc' H).card = (AttSet G cyc H).card := card_AttSet_neg
  have hshort' : ∀ x y : Fin L, IsNextAtt G cyc' H x y → fdist x y ≤ 3 := by
    intro x y hxy
    have hback := isNextAtt_neg hL hxy
    have : IsNextAtt G cyc H (-y) (-x) := by
      simpa [cyc', neg_neg] using hback
    have := hshort (-y) (-x) this
    rwa [fdist_neg_eq hL y x] at this
  have hres := cone_short_seg0_u0_nbrs_multi (isLongestCycle_neg hmax) hconn
    (fun x hx t => hdisj x hx (-t))
    (fun x hx z hz h => by obtain ⟨t, ht⟩ := hHno x hx z hz h; exact ⟨-t, by simpa [cyc', neg_neg] using ht⟩)
    hHne (hcard ▸ hr3) (hcard ▸ halpha) hshort'
    (fun t ht => by simpa [cyc', neg_neg] using huniv (-t) (fun he => ht (by rw [← neg_neg t, he])))
    (isNextAtt_neg hL hlast_next)
    (by rw [fdist_neg_eq hL]; exact hsegLast)
    (by simpa [cyc', neg_cSucc_eq hL, neg_neg] using hadj)
  rcases hres with he | hV
  · left; simpa [cyc', neg_cSucc_eq hL, neg_neg] using he
  · right
    obtain ⟨t, ht, rfl⟩ := mem_Vatt.mp hV
    exact mem_Vatt.mpr ⟨-t, ht, rfl⟩

/-- **Zero-`hsingle` upgrade of Module #129 (`cone_both_neighbors_isolated_all_len2`, Module #204):**
Both `cyc (cSucc i0)` and `cyc (cPred i0)` have ZERO cross-edges in `G - Vatt`
to any other segment or off-cycle vertex for ALL `r ≥ 3`, `L = 3r`! -/
theorem cone_both_neighbors_isolated_all_len2_multi {G : SimpleGraph V} {L : ℕ}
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
    (hall3 : ∀ a c : Fin L, IsNextAtt G cyc H a c → fdist a c = 3) :
    (∀ y : V, G.Adj (cyc (cSucc i0)) y →
      y = cyc (cSucc (cSucc i0)) ∨ y ∈ Vatt G cyc H) ∧
    (∀ y : V, G.Adj (cyc (cPred i0)) y →
      y = cyc (cPred (cPred i0)) ∨ y ∈ Vatt G cyc H) :=
  ⟨fun _ h => cone_short_seg0_u0_nbrs_multi hmax hconn hdisj hHno hHne hr3 halpha
      (fun a c hac => le_of_eq (hall3 a c hac)) huniv hi0_next (hall3 i0 a1 hi0_next) h,
   fun _ h => cone_short_segLast_wlast_nbrs_multi hmax hconn hdisj hHno hHne hr3 halpha
      (fun a c hac => le_of_eq (hall3 a c hac)) huniv hlast_next (hall3 alast i0 hlast_next) h⟩

end ProofGen.Conjecture199.BJLemmaVConeShortIsoMirror
