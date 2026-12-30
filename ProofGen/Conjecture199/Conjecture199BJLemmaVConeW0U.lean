import ProofGen.Conjecture199.Conjecture199BJLemmaVConeU0W

/-!
# WOWII Conjecture 199 — Mirror All-`r`, All-`L` Universal-Attachment Obstruction (Module #124)

Exact mirror of Module #123 (`cone_no_u0_adj_wj_of_len2`) via cycle reversal
`cyc' i = cyc (-i)`:

For **ALL `L ≥ 6`**, **ALL `r ≥ 3`**, and **arbitrary off-cycle components**
(no `hsingle`, no `NotInK`, no `α` bound):
if `cyc i0` is universal on `cyc`, and `(a, u_j, w_j, b)` is ANY length-2
segment avoiding `i0` (`a ≠ i0`, `b ≠ i0`, `fdist a b = 3`,
`pos i0 a < pos i0 b`, `pos i0 b < L - 1`), then:

    `¬ G.Adj (cyc (cPred i0)) (cyc (cSucc a))`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeW0U

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJLemmaVConeU0W
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Helper:** `pos` under negation on `Fin L` (`L ≥ 1`). -/
private lemma pos_neg_eq {L : ℕ} (hL : 0 < L) (base x : Fin L) (hx : x ≠ base) :
    pos (-base) (-x) = L - pos base x := by
  have hL_pos : 0 < L := hL
  have hx_lt := x.isLt
  have hb_lt := base.isLt
  have hpos_val : ∀ (a b : Fin L), pos a b = (b.val + L - a.val) % L := by
    intro a b
    have hspec : next^[pos a b] a = b := next_iter_fdist a b
    have hiter : ∀ (s : ℕ), (next^[s] a).val = (a.val + s) % L := by
      intro s
      induction s with
      | zero => simp [Nat.mod_eq_of_lt a.isLt]
      | succ s ih =>
        rw [Function.iterate_succ_apply']
        change ((next^[s] a).val + 1) % L = (a.val + (s + 1)) % L
        rw [ih, Nat.mod_add_mod, Nat.add_assoc]
    have hv := congrArg Fin.val hspec
    rw [hiter] at hv
    have hp := pos_lt a b
    have ha := a.isLt; have hb := b.isLt
    by_cases hle : a.val ≤ b.val
    · have : a.val + pos a b = b.val := by
        by_cases hlt : a.val + pos a b < L
        · rwa [Nat.mod_eq_of_lt hlt] at hv
        · have : a.val + pos a b - L = b.val := by
            rw [show a.val + pos a b = (a.val + pos a b - L) + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; exact hv
          omega
      rw [show b.val + L - a.val = (b.val - a.val) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hgt : L ≤ a.val + pos a b := by
        by_contra hlt
        rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have : a.val + pos a b - L = b.val := by
        rw [show a.val + pos a b = (a.val + pos a b - L) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; exact hv
      rw [Nat.mod_eq_of_lt (by omega : b.val + L - a.val < L)]
      omega
  have h1 : pos base x = (x.val + L - base.val) % L := hpos_val base x
  have h2 : pos (-base) (-x) = ((-x).val + L - (-base).val) % L := hpos_val (-base) (-x)
  have hnx : (-x).val = (L - x.val) % L := by
    change (L - x.val) % L = (L - x.val) % L; rfl
  have hnb : (-base).val = (L - base.val) % L := by
    change (L - base.val) % L = (L - base.val) % L; rfl
  have hne_val : x.val ≠ base.val := fun h => hx (Fin.ext h)
  rw [h1, h2, hnx, hnb]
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

/-- **Mirror all-`r`, all-`L` universal-attachment obstruction (Module #124):**
If `cyc i0` is universal on `cyc`, and `(a, u_j, w_j, b)` is ANY length-2
segment avoiding `i0` with `pos i0 a < pos i0 b < L - 1`, then
`cyc (cPred i0)` is NOT adjacent to `cyc (cSucc a)`. -/
theorem cone_no_w0_adj_uj_of_len2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a b : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha_att : AttIdx G cyc H a)
    (hb_att : AttIdx G cyc H b)
    (ha_ne : a ≠ i0) (hb_ne : b ≠ i0)
    (hf3 : fdist a b = 3)
    (hord : pos i0 a < pos i0 b)
    (hpos_w0 : pos i0 b < L - 1) :
    ¬ G.Adj (cyc (cPred i0)) (cyc (cSucc a)) := by
  have hL : 3 ≤ L := hmax.1.1
  have hcSucc_neg : ∀ i : Fin L, cSucc (-i) = -(cPred i) := by
    intro i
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
  have hcPred_neg : ∀ i : Fin L, cPred (-i) = -(cSucc i) := by
    intro i
    have hc := hcSucc_neg (cSucc i)
    rw [cPred_cSucc] at hc
    have := congrArg cPred hc
    rw [cPred_cSucc] at this
    exact this.symm
  let cyc' : Fin L → V := fun i => cyc (-i)
  have hmax' : IsLongestCycle G L cyc' := by
    refine ⟨⟨hmax.1.1, fun x y h => neg_injective (hmax.1.2.1 h), fun i => ?_⟩, hmax.2⟩
    change G.Adj (cyc (-i)) (cyc (-(cSucc i)))
    rw [← hcPred_neg i]
    have h := hmax.1.2.2 (cPred (-i))
    rw [cSucc_cPred] at h
    exact h.symm
  have hdisj' : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc' i := fun x hx i => hdisj x hx (-i)
  have huniv' : ∀ i : Fin L, i ≠ -i0 → G.Adj (cyc' (-i0)) (cyc' i) := by
    intro i hi
    change G.Adj (cyc (-(-i0))) (cyc (-i))
    rw [neg_neg]
    exact huniv (-i) (fun he => hi (by rw [← he, neg_neg]))
  have hb_att' : AttIdx G cyc' H (-b) := by
    change AttIdx G cyc H (-(-b)); rw [neg_neg]; exact hb_att
  have ha_att' : AttIdx G cyc' H (-a) := by
    change AttIdx G cyc H (-(-a)); rw [neg_neg]; exact ha_att
  have hpb : pos (-i0) (-b) = L - pos i0 b := pos_neg_eq (by omega) i0 b hb_ne
  have hpa : pos (-i0) (-a) = L - pos i0 a := pos_neg_eq (by omega) i0 a ha_ne
  have hf3' : fdist (-b) (-a) = 3 := by
    have h1 := fdist_eq_sub_of_pos_le (-i0) (-b) (-a) (by omega : pos (-i0) (-b) ≤ pos (-i0) (-a))
    have h2 := fdist_eq_sub_of_pos_le i0 a b (le_of_lt hord)
    omega
  have hno := cone_no_u0_adj_wj_of_len2 hmax' hconn hdisj'
    (i0 := -i0) (a := -b) (b := -a)
    huniv' hb_att' ha_att'
    (fun he => hb_ne (neg_injective he)) (fun he => ha_ne (neg_injective he))
    hf3' (by omega) (by omega)
  change ¬ G.Adj (cyc (-(cSucc (-i0)))) (cyc (-(cPred (-a)))) at hno
  rwa [hcSucc_neg i0, neg_neg, hcPred_neg a, neg_neg] at hno

end ProofGen.Conjecture199.BJLemmaVConeW0U