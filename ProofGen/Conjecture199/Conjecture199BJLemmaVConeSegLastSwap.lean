import ProofGen.Conjecture199.Conjecture199BJLemmaVConeSeg0Swap

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 6`: `ulast`–`wlast` Two-Edge Swap Kills (Module #245)

Exact mirror of **Module #244** (`BJLemmaVConeSeg0Swap`) under cycle reversal
`cyc' j := cyc (-j)`, for universal-adjacent length-2 last segment
`segLast = (alast, ulast, wlast, i0)` (`pos i0 alast = L - 3`, `i0 ~ h`, `alast ~ h`):

1. **`cone_segLast_not_wlast_k_and_ulast_cPred_k`**:
   For `1 ≤ pos i0 k` and `pos i0 k + 3 ≤ L`: `wlast ~ k → ¬ (ulast ~ cPred k)`.
2. **`cone_segLast_not_ulast_k_and_wlast_cPred_k`**:
   For `1 ≤ pos i0 k` and `pos i0 k + 3 ≤ L`: `ulast ~ k → ¬ (wlast ~ cPred k)`.
3. **`cone_segLast_not_wlast_k_and_ulast_cSucc_k`**:
   For `pos i0 k + 4 ≤ L`: `wlast ~ k → ¬ (ulast ~ cSucc k)`.
4. **`cone_segLast_not_ulast_k_and_wlast_cSucc_k`**:
   For `pos i0 k + 4 ≤ L`: `ulast ~ k → ¬ (wlast ~ cSucc k)`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeSegLastSwap

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJLemmaVConeSeg0Swap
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
          show (x.val + L - 1) % L = x.val - 1 by
            rw [Nat.mod_eq_sub_mod (by omega), show x.val + L - 1 - L = x.val - 1 by omega,
              Nat.mod_eq_of_lt (by omega)],
          Nat.mod_eq_of_lt (by omega : L - (x.val - 1) < L)]; omega

private lemma neg_cPred_eq {L : ℕ} (hL : 3 ≤ L) (x : Fin L) : cPred (-x) = -cSucc x := by
  have h1 := neg_cSucc_eq hL (cSucc x)
  rw [cPred_cSucc] at h1
  have := congrArg cPred h1
  rw [cPred_cSucc] at this
  exact this.symm

private lemma pos_neg_eq {L : ℕ} (hL : 3 ≤ L) (x y : Fin L) : pos (-x) (-y) = fdist y x := by
  rw [pos, fdist, fdist, Fin.val_neg', Fin.val_neg']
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

private lemma rev_isLongest {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) :
    IsLongestCycle G L (fun j => cyc (-j)) := by
  have hneg_inj : Function.Injective (Neg.neg : Fin L → Fin L) := fun _ _ h => by
    simpa using congrArg Neg.neg h
  refine ⟨⟨hmax.1.1, hmax.1.2.1.comp hneg_inj, fun j => ?_⟩, hmax.2⟩
  have hstep : cSucc (-cSucc j) = -j := by rw [neg_cSucc_eq hmax.1.1, cPred_cSucc]
  have := hmax.1.2.2 (-cSucc j)
  simpa [hstep] using this.symm

/-- **Mirror two-edge swap kill (`wlast ~ k ⇒ ¬ (ulast ~ cPred k)`, ALL `r ≥ 3`, ALL `L ≥ 6`) (Module #245).** -/
theorem cone_segLast_not_wlast_k_and_ulast_cPred_k {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 alast k : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (hpos_al : pos i0 alast = L - 3)
    (hk_lo : 2 ≤ pos i0 k)
    (hk_hi : pos i0 k + 3 ≤ L)
    (hwlk : G.Adj (cyc (cPred i0)) (cyc k)) :
    ¬ G.Adj (cyc (cSucc alast)) (cyc (cPred k)) := fun hulpk => by
  have hL : 3 ≤ L := hmax.1.1
  have hmax' := rev_isLongest hmax
  have hpos_al' : pos (-i0) (-alast) = 3 := by
    rw [pos_neg_eq hL]
    have hsum := BJCompLemma6.fdist_add_fdist_eq (i := i0) (j := alast) (fun he => by
      have := congrArg (pos i0) he; rw [pos_self] at this; omega)
    change pos i0 alast + fdist alast i0 = L at hsum; omega
  have hpos_k' : pos (-i0) (-k) = L - pos i0 k := by
    rw [pos_neg_eq hL]
    have hsum := BJCompLemma6.fdist_add_fdist_eq (i := i0) (j := k) (fun he => by
      have := congrArg (pos i0) he; rw [pos_self] at this; omega)
    change pos i0 k + fdist k i0 = L at hsum; omega
  have hk_lt : pos i0 k < L := fdist_lt i0 k
  exact cone_seg0_not_u0_k_and_w0_cSucc_k hmax' (fun x hx i => hdisj x hx (-i))
    (i0 := -i0) (a1 := -alast) (k := -k) (h := h) hhH
    (by simpa using h0h) (by simpa using halh) hpos_al' (by omega) (by omega)
    (by simpa [neg_cSucc_eq hL] using hwlk)
    (by simpa [neg_cPred_eq hL, neg_cSucc_eq hL] using hulpk)

/-- **Mirror two-edge swap kill (`ulast ~ k ⇒ ¬ (wlast ~ cPred k)`, ALL `r ≥ 3`, ALL `L ≥ 6`) (Module #245).** -/
theorem cone_segLast_not_ulast_k_and_wlast_cPred_k {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 alast k : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (hpos_al : pos i0 alast = L - 3)
    (hk_lo : 2 ≤ pos i0 k)
    (hk_hi : pos i0 k + 3 ≤ L)
    (hulk : G.Adj (cyc (cSucc alast)) (cyc k)) :
    ¬ G.Adj (cyc (cPred i0)) (cyc (cPred k)) := fun hwlpk => by
  have hL : 3 ≤ L := hmax.1.1
  have hmax' := rev_isLongest hmax
  have hpos_al' : pos (-i0) (-alast) = 3 := by
    rw [pos_neg_eq hL]
    have hsum := BJCompLemma6.fdist_add_fdist_eq (i := i0) (j := alast) (fun he => by
      have := congrArg (pos i0) he; rw [pos_self] at this; omega)
    change pos i0 alast + fdist alast i0 = L at hsum; omega
  have hpos_k' : pos (-i0) (-k) = L - pos i0 k := by
    rw [pos_neg_eq hL]
    have hsum := BJCompLemma6.fdist_add_fdist_eq (i := i0) (j := k) (fun he => by
      have := congrArg (pos i0) he; rw [pos_self] at this; omega)
    change pos i0 k + fdist k i0 = L at hsum; omega
  have hk_lt : pos i0 k < L := fdist_lt i0 k
  exact cone_seg0_not_w0_k_and_u0_cSucc_k hmax' (fun x hx i => hdisj x hx (-i))
    (i0 := -i0) (a1 := -alast) (k := -k) (h := h) hhH
    (by simpa using h0h) (by simpa using halh) hpos_al' (by omega) (by omega)
    (by simpa [neg_cPred_eq hL] using hulk)
    (by simpa [neg_cSucc_eq hL] using hwlpk)

/-- **Mirror two-edge swap kill (`wlast ~ k ⇒ ¬ (ulast ~ cSucc k)`, ALL `r ≥ 3`, ALL `L ≥ 6`) (Module #245).** -/
theorem cone_segLast_not_wlast_k_and_ulast_cSucc_k {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 alast k : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (hpos_al : pos i0 alast = L - 3)
    (hk_lo : 1 ≤ pos i0 k)
    (hk_hi : pos i0 k + 4 ≤ L)
    (hwlk : G.Adj (cyc (cPred i0)) (cyc k)) :
    ¬ G.Adj (cyc (cSucc alast)) (cyc (cSucc k)) := fun hulck => by
  have hL : 3 ≤ L := hmax.1.1
  have hne : cSucc k ≠ i0 := fun he => by
    have : k = cPred i0 := by rw [← cPred_cSucc k, he]
    have := congrArg (pos i0) this
    rw [BJCompLemma5.pos_cPred_self hL i0] at this; omega
  have hp_ck : pos i0 (cSucc k) = pos i0 k + 1 := pos_cSucc_of_ne (base := i0) hne
  exact cone_segLast_not_ulast_k_and_wlast_cPred_k hmax hdisj hhH h0h halh hpos_al
    (k := cSucc k) (by omega) (by omega) hulck (by simpa [cPred_cSucc] using hwlk)

/-- **Mirror two-edge swap kill (`ulast ~ k ⇒ ¬ (wlast ~ cSucc k)`, ALL `r ≥ 3`, ALL `L ≥ 6`) (Module #245).** -/
theorem cone_segLast_not_ulast_k_and_wlast_cSucc_k {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 alast k : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (hpos_al : pos i0 alast = L - 3)
    (hk_lo : 1 ≤ pos i0 k)
    (hk_hi : pos i0 k + 4 ≤ L)
    (hulk : G.Adj (cyc (cSucc alast)) (cyc k)) :
    ¬ G.Adj (cyc (cPred i0)) (cyc (cSucc k)) := fun hwlck => by
  have hL : 3 ≤ L := hmax.1.1
  have hne : cSucc k ≠ i0 := fun he => by
    have : k = cPred i0 := by rw [← cPred_cSucc k, he]
    have := congrArg (pos i0) this
    rw [BJCompLemma5.pos_cPred_self hL i0] at this; omega
  have hp_ck : pos i0 (cSucc k) = pos i0 k + 1 := pos_cSucc_of_ne (base := i0) hne
  exact cone_segLast_not_wlast_k_and_ulast_cPred_k hmax hdisj hhH h0h halh hpos_al
    (k := cSucc k) (by omega) (by omega) hwlck (by simpa [cPred_cSucc] using hulk)

end ProofGen.Conjecture199.BJLemmaVConeSegLastSwap
