import ProofGen.Conjecture199.Conjecture199BJLemmaVConePairObs

/-!
# WOWII Conjecture 199 — Mirror All-`r`, All-`L` Pair Obstruction (Module #131)

Exact mirror of Module #130 (`cone_not_both_u0_a1_and_w0_u1`) via cycle
reversal `cyc' i = cyc (-i)`:

1. **`cone_not_both_wlast_alast_and_ulast_wprev`**:
   For **ALL `L ≥ 6`**, **ALL `r ≥ 2`**, and **arbitrary off-cycle components**:
   if `cyc i0` is adjacent to `h ∈ H` and `a ∈ AttSet` sits at
   `pos i0 a = L - 3`, then `w_last ~ a` and `u_last ~ cPred a` cannot both hold.

2. **`cone_not_adj_u0_a1_of_w0_u1`** and **`cone_not_adj_wlast_alast_of_ulast_wprev`**:
   Immediate contrapositive wrappers.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConePairMirror

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJLemmaVConePairObs
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cSucc_neg_m {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : cSucc (-i) = -(cPred i) := by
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

private lemma cPred_neg_m {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : cPred (-i) = -(cSucc i) := by
  have hc := cSucc_neg_m hL (cSucc i)
  rw [cPred_cSucc] at hc
  have := congrArg cPred hc
  rw [cPred_cSucc] at this
  exact this.symm

private lemma pos_neg_m {L : ℕ} (hL : 3 ≤ L) (base x : Fin L) (hx : x ≠ base) :
    pos (-base) (-x) = L - pos base x := by
  have hpos_val : ∀ (a b : Fin L), pos a b = (b.val + L - a.val) % L := by
    intro a b
    have hspec : next^[pos a b] a = b := next_iter_fdist a b
    have hiter : ∀ (s : ℕ), (next^[s] a).val = (a.val + s) % L := by
      intro s; induction s with
      | zero => simp [Nat.mod_eq_of_lt a.isLt]
      | succ s ih =>
        rw [Function.iterate_succ_apply']
        change ((next^[s] a).val + 1) % L = (a.val + (s + 1)) % L
        rw [ih, Nat.mod_add_mod, Nat.add_assoc]
    have hv := congrArg Fin.val hspec
    rw [hiter] at hv
    have hp := pos_lt a b; have ha := a.isLt; have hb := b.isLt
    by_cases hle : a.val ≤ b.val
    · have : a.val + pos a b = b.val := by
        by_cases hlt : a.val + pos a b < L
        · rwa [Nat.mod_eq_of_lt hlt] at hv
        · have : a.val + pos a b - L = b.val := by
            rw [show a.val + pos a b = (a.val + pos a b - L) + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; exact hv
          omega
      rw [show b.val + L - a.val = (b.val - a.val) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · have hgt : L ≤ a.val + pos a b := by
        by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have : a.val + pos a b - L = b.val := by
        rw [show a.val + pos a b = (a.val + pos a b - L) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; exact hv
      rw [Nat.mod_eq_of_lt (by omega : b.val + L - a.val < L)]; omega
  rw [hpos_val (-base) (-x), hpos_val base x]
  have hx_lt := x.isLt; have hb_lt := base.isLt
  have hnx : (-x).val = (L - x.val) % L := rfl
  have hnb : (-base).val = (L - base.val) % L := rfl
  have hne_val : x.val ≠ base.val := fun h => hx (Fin.ext h)
  rw [hnx, hnb]
  by_cases hxb : base.val < x.val
  · have hpos_eq : (x.val + L - base.val) % L = x.val - base.val := by
      rw [show x.val + L - base.val = (x.val - base.val) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hpos_eq]
    by_cases hbx0 : base.val = 0
    · rw [hbx0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero,
          Nat.mod_eq_of_lt (by omega : L - x.val < L),
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : L - x.val < L)]
      simp
    · rw [Nat.mod_eq_of_lt (by omega : L - x.val < L),
          Nat.mod_eq_of_lt (by omega : L - base.val < L),
          show (L - x.val) + L - (L - base.val) = L - (x.val - base.val) by omega,
          Nat.mod_eq_of_lt (by omega)]
  · have hlt : x.val < base.val := by omega
    have hpos_eq : (x.val + L - base.val) % L = x.val + L - base.val := by
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hpos_eq]
    by_cases hx0 : x.val = 0
    · rw [hx0, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : L - base.val < L),
          show L - (L - base.val) = base.val by omega,
          Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega : L - x.val < L),
          Nat.mod_eq_of_lt (by omega : L - base.val < L),
          show (L - x.val) + L - (L - base.val) = (base.val - x.val) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega

/-- **Mirror all-`r`, all-`L` adjacent-segment pair obstruction (Module #131):**
If `cyc i0` is adjacent to `h ∈ H` and `a ∈ AttSet` sits at `pos i0 a = L - 3`,
then `w_last ~ a` and `u_last ~ cPred a` cannot both hold. -/
theorem cone_not_both_wlast_alast_and_ulast_wprev {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hL6 : 6 ≤ L)
    {i0 a : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (hah : G.Adj (cyc a) h)
    (hpos_a : pos i0 a = L - 3)
    (hwlast_a : G.Adj (cyc (cPred i0)) (cyc a))
    (hulast_wp : G.Adj (cyc (cPred (cPred i0))) (cyc (cPred a))) :
    False := by
  have hL : 3 ≤ L := hmax.1.1
  let cyc' : Fin L → V := fun i => cyc (-i)
  have hmax' : IsLongestCycle G L cyc' := by
    refine ⟨⟨hmax.1.1, fun x y h => neg_injective (hmax.1.2.1 h), fun i => ?_⟩, hmax.2⟩
    change G.Adj (cyc (-i)) (cyc (-(cSucc i)))
    rw [← cPred_neg_m hL i]
    have hm := hmax.1.2.2 (cPred (-i))
    rw [cSucc_cPred] at hm
    exact hm.symm
  have hdisj' : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc' i := fun x hx i => hdisj x hx (-i)
  have ha_ne : a ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega
  have hpos_a' : pos (-i0) (-a) = 3 := by
    rw [pos_neg_m hL i0 a ha_ne, hpos_a]; omega
  exact cone_not_both_u0_a1_and_w0_u1 hmax' hdisj' hL6
    (i0 := -i0) (a := -a) hhH
    (by change G.Adj (cyc (-(-i0))) h; rw [neg_neg]; exact h0h)
    (by change G.Adj (cyc (-(-a))) h; rw [neg_neg]; exact hah)
    hpos_a'
    (by change G.Adj (cyc (-(cSucc (-i0)))) (cyc (-(-a)))
        rw [cSucc_neg_m hL i0, neg_neg, neg_neg]; exact hwlast_a)
    (by change G.Adj (cyc (-(cSucc (cSucc (-i0))))) (cyc (-(cSucc (-a))))
        rw [cSucc_neg_m hL i0, cSucc_neg_m hL (cPred i0), cSucc_neg_m hL a, neg_neg, neg_neg]
        exact hulast_wp)

/-- Contrapositive wrapper for Module #130. -/
theorem cone_not_adj_u0_a1_of_w0_u1 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hL6 : 6 ≤ L)
    {i0 a : Fin L} {h : V}
    (hhH : h ∈ H) (h0h : G.Adj (cyc i0) h) (hah : G.Adj (cyc a) h)
    (hpos_a : pos i0 a = 3)
    (hw0_u1 : G.Adj (cyc (cSucc (cSucc i0))) (cyc (cSucc a))) :
    ¬ G.Adj (cyc (cSucc i0)) (cyc a) :=
  fun hu0_a => cone_not_both_u0_a1_and_w0_u1 hmax hdisj hL6 hhH h0h hah hpos_a hu0_a hw0_u1

/-- Contrapositive wrapper for Module #131. -/
theorem cone_not_adj_wlast_alast_of_ulast_wprev {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hL6 : 6 ≤ L)
    {i0 a : Fin L} {h : V}
    (hhH : h ∈ H) (h0h : G.Adj (cyc i0) h) (hah : G.Adj (cyc a) h)
    (hpos_a : pos i0 a = L - 3)
    (hulast_wp : G.Adj (cyc (cPred (cPred i0))) (cyc (cPred a))) :
    ¬ G.Adj (cyc (cPred i0)) (cyc a) :=
  fun hwlast_a => cone_not_both_wlast_alast_and_ulast_wprev hmax hdisj hL6 hhH h0h hah
    hpos_a hwlast_a hulast_wp

end ProofGen.Conjecture199.BJLemmaVConePairMirror