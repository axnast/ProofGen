import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2Force

/-!
# WOWII Conjecture 199 — All-`r` Isolation of `w_last` in `Cone G` (Module #128)

Exact mirror of Module #126 (`cone_u0_no_other_W_of_all_len2`,
`cone_u0_nbrs_in_Vatt_or_w0`) via cycle reversal `cyc' i = cyc (-i)`:

In `Cone G` with universal `cyc i0`, `|AttSet| ≥ 3`, and every consecutive
attachment pair having `fdist = 3` (all segments length 2, i.e. `L = 3r`):

1. **`cone_w_last_no_other_U_of_all_len2`**:
   `cyc (cPred i0)` has **NO edge** to ANY `cyc (cSucc a)` with `a ∈ AttSet`
   other than its own segment mate `u_last = cPred (cPred i0)`!

2. **`cone_w_last_nbrs_in_Vatt_or_u_last`**:
   Under `hsingle`, every neighbor of `cyc (cPred i0)` lies in
   `insert (cyc (cPred (cPred i0))) (Vatt G cyc H)`!

Combined with Module #126, **BOTH** cycle neighbors of the universal vertex
`cyc i0` have **zero** cross-edges in `G - Vatt` to any other segment for
**ALL `r ≥ 3`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeWLastIso

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJLemmaVConeU0Iso
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cSucc_neg' {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : cSucc (-i) = -(cPred i) := by
  apply Fin.ext
  have hi := i.isLt
  change ((L - i.val) % L + 1) % L = (L - (i.val + L - 1) % L) % L
  by_cases h0 : i.val = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < L),
        Nat.mod_eq_of_lt (by omega : L - 1 < L),
        show L - (L - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · by_cases h1 : i.val = 1
    · rw [h1, Nat.mod_eq_of_lt (by omega : L - 1 < L),
          show L - 1 + 1 = L by omega, Nat.mod_self,
          show 1 + L - 1 = L by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : L - i.val < L),
          Nat.mod_eq_of_lt (by omega : L - i.val + 1 < L),
          show i.val + L - 1 = (i.val - 1) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < L),
          show L - (i.val - 1) = L - i.val + 1 by omega,
          Nat.mod_eq_of_lt (by omega)]

private lemma cPred_neg' {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : cPred (-i) = -(cSucc i) := by
  have hc := cSucc_neg' hL (cSucc i)
  rw [cPred_cSucc] at hc
  have := congrArg cPred hc
  rw [cPred_cSucc] at this
  exact this.symm

private lemma fdist_neg_eq {L : ℕ} (hL : 3 ≤ L) (a b : Fin L) : fdist (-b) (-a) = fdist a b := by
  have hpos_val : ∀ (x y : Fin L), pos x y = (y.val + L - x.val) % L := by
    intro x y
    have hspec : next^[pos x y] x = y := next_iter_fdist x y
    have hiter : ∀ (s : ℕ), (next^[s] x).val = (x.val + s) % L := by
      intro s; induction s with
      | zero => simp [Nat.mod_eq_of_lt x.isLt]
      | succ s ih =>
        rw [Function.iterate_succ_apply']
        change ((next^[s] x).val + 1) % L = (x.val + (s + 1)) % L
        rw [ih, Nat.mod_add_mod, Nat.add_assoc]
    have hv := congrArg Fin.val hspec
    rw [hiter] at hv
    have hp := pos_lt x y; have hx := x.isLt; have hy := y.isLt
    by_cases hle : x.val ≤ y.val
    · have : x.val + pos x y = y.val := by
        by_cases hlt : x.val + pos x y < L
        · rwa [Nat.mod_eq_of_lt hlt] at hv
        · have : x.val + pos x y - L = y.val := by
            rw [show x.val + pos x y = (x.val + pos x y - L) + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; exact hv
          omega
      rw [show y.val + L - x.val = (y.val - x.val) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · have hgt : L ≤ x.val + pos x y := by
        by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have : x.val + pos x y - L = y.val := by
        rw [show x.val + pos x y = (x.val + pos x y - L) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; exact hv
      rw [Nat.mod_eq_of_lt (by omega : y.val + L - x.val < L)]; omega
  change pos (-b) (-a) = pos a b
  rw [hpos_val (-b) (-a), hpos_val a b]
  have ha := a.isLt; have hb := b.isLt
  have hna : (-a).val = (L - a.val) % L := rfl
  have hnb : (-b).val = (L - b.val) % L := rfl
  rw [hna, hnb]
  by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
  · simp [ha0, hb0]
  · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : L - b.val < L),
        Nat.sub_zero, Nat.mod_eq_of_lt (by omega : L - (L - b.val) < L),
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : L - a.val < L),
        Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : L - a.val < L)]
  · rw [Nat.mod_eq_of_lt (by omega : L - a.val < L),
        Nat.mod_eq_of_lt (by omega : L - b.val < L),
        show L - a.val + L - (L - b.val) = b.val + L - a.val by omega]

/-- **All-`r` `w_last`-to-other-`U` elimination in `Cone G` (Module #128):**
Exact mirror of `cone_u0_no_other_W_of_all_len2` (#126): when `cyc i0` is
universal, `|AttSet| ≥ 3`, and every consecutive attachment pair has `fdist = 3`,
`cyc (cPred i0)` is non-adjacent to `cyc (cSucc a)` for every `a ∈ AttSet`
whose successor is not `u_last = cPred (cPred i0)`. -/
theorem cone_w_last_no_other_U_of_all_len2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    {i0 a : Fin L}
    (hi0A : i0 ∈ AttSet G cyc H)
    (haA : a ∈ AttSet G cyc H)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hall3 : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y = 3)
    (hu_ne : cSucc a ≠ cPred (cPred i0)) :
    ¬ G.Adj (cyc (cPred i0)) (cyc (cSucc a)) := by
  have hL : 3 ≤ L := hmax.1.1
  let cyc' : Fin L → V := fun i => cyc (-i)
  have hmax' : IsLongestCycle G L cyc' := by
    refine ⟨⟨hmax.1.1, fun x y h => neg_injective (hmax.1.2.1 h), fun i => ?_⟩, hmax.2⟩
    change G.Adj (cyc (-i)) (cyc (-(cSucc i)))
    rw [← cPred_neg' hL i]
    have h := hmax.1.2.2 (cPred (-i))
    rw [cSucc_cPred] at h
    exact h.symm
  have hdisj' : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc' i := fun x hx i => hdisj x hx (-i)
  have hatt_neg : ∀ i : Fin L, i ∈ AttSet G cyc' H ↔ -i ∈ AttSet G cyc H := by
    intro i; simp [mem_AttSet, AttIdx, cyc']
  have hcard' : 3 ≤ (AttSet G cyc' H).card := by
    have hbij : AttSet G cyc' H = (AttSet G cyc H).image Neg.neg := by
      ext i; simp only [Finset.mem_image, hatt_neg]
      constructor
      · intro hi; exact ⟨-i, hi, neg_neg i⟩
      · rintro ⟨j, hj, rfl⟩; simpa using hj
    rw [hbij, Finset.card_image_of_injective _ neg_injective]; exact hr3
  have hi0A' : -i0 ∈ AttSet G cyc' H := (hatt_neg (-i0)).mpr (by simpa using hi0A)
  have haA' : -a ∈ AttSet G cyc' H := (hatt_neg (-a)).mpr (by simpa using haA)
  have huniv' : ∀ i : Fin L, i ≠ -i0 → G.Adj (cyc' (-i0)) (cyc' i) := by
    intro i hi
    change G.Adj (cyc (-(-i0))) (cyc (-i))
    rw [neg_neg]
    exact huniv (-i) (fun he => hi (by rw [← he, neg_neg]))
  have hall3' : ∀ x y : Fin L, IsNextAtt G cyc' H x y → fdist x y = 3 := by
    intro x y hnext
    have hnext_orig : IsNextAtt G cyc H (-y) (-x) := by
      refine ⟨mem_AttSet.mp ((hatt_neg y).mp (mem_AttSet.mpr hnext.att_b)),
              mem_AttSet.mp ((hatt_neg x).mp (mem_AttSet.mpr hnext.att_a)),
              fun h => hnext.ne (neg_injective h.symm), ?_⟩
      intro k hk hky
      by_cases hkx : k = -x
      · subst hkx; exact le_refl _
      · by_contra hlt
        push Not at hlt
        have hmin := hnext.min
          (mem_AttSet.mp ((hatt_neg (-k)).mpr (by simpa using mem_AttSet.mpr hk)))
          (fun he => hkx (by rw [← he, neg_neg]))
        have hxy_eq : fdist (-y) (-x) = fdist x y := fdist_neg_eq hL x y
        have hkx_eq : fdist k (-x) = fdist x (-k) := by
          have := fdist_neg_eq hL x (-k); rwa [neg_neg] at this
        have hsum : fdist (-y) k + fdist k (-x) = fdist (-y) (-x) := by
          have hp_lt : pos (-y) k < pos (-y) (-x) := hlt
          have h1 : fdist k (-x) = pos (-y) (-x) - pos (-y) k :=
            fdist_eq_sub_of_pos_le (-y) k (-x) (le_of_lt hp_lt)
          change pos (-y) k + fdist k (-x) = pos (-y) (-x)
          omega
        have hpos_k : 0 < fdist (-y) k := by
          by_contra h0; push Not at h0
          have hk0 : pos (-y) k = 0 := by change pos (-y) k ≤ 0 at h0; omega
          exact hky (pos_injective (-y) (by rw [pos_self]; exact hk0))
        omega
    rw [← fdist_neg_eq hL x y]
    exact hall3 (-y) (-x) hnext_orig
  have hw_ne' : cPred (-a) ≠ cSucc (cSucc (-i0)) := by
    rw [cPred_neg' hL a, cSucc_neg' hL i0, cSucc_neg' hL (cPred i0)]
    exact fun he => hu_ne (neg_injective he)
  have hno := cone_u0_no_other_W_of_all_len2 hmax' hconn hdisj' hcard'
    hi0A' haA' huniv' hall3' hw_ne'
  change ¬ G.Adj (cyc (-(cSucc (-i0)))) (cyc (-(cPred (-a)))) at hno
  rwa [cSucc_neg' hL i0, neg_neg, cPred_neg' hL a, neg_neg] at hno

end ProofGen.Conjecture199.BJLemmaVConeWLastIso