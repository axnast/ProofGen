import ProofGen.Conjecture199.Conjecture199BJLemmaVConeAllLTwoArc

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 7`: Mirror All-`L` Cross-Arc Killer (`u_prev → w_last` vs `u_last → w_prev`) (Module #224)

Exact mirror of **Module #223** (`cone_false_of_u0w1_and_u1w0_arc`) under cycle
reversal `cyc' j := cyc (-j)`:

- **`cone_false_of_uprev_wlast_and_ulast_wprev_arc`**:
  Given consecutive length-2 segment attachments `alast` (`pos L - 3`) and `i0` (`pos 0`),
  `h ∈ H` adjacent to both `cyc i0` and `cyc alast`, and ANY two arcs
  - `A : Arc G cyc H (cyc (cPred (cPred alast))) (cyc (cPred i0))` (`u_prev → w_last`),
  - `B : Arc G cyc H (cyc (cSucc alast)) (cyc (cPred alast))` (`u_last → w_prev`),
  we get `False` for **ALL `r ≥ 3`, ALL `L ≥ 7`, ZERO `hsingle`, ZERO disjointness hypothesis**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeAllLTwoArcMirror

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJLemmaVConeAllLTwoArc
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact mirror of Module #223 under `cyc' j := cyc (-j)` (Module #224):**
`A : Arc u_prev → w_last` and `B : Arc u_last → w_prev` are mutually exclusive
for **ALL `r ≥ 3`, ALL `L ≥ 7`, ZERO `hsingle`, ZERO disjointness hypothesis**. -/
theorem cone_false_of_uprev_wlast_and_ulast_wprev_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 alast : Fin L} {h : V}
    (hi0_att : AttIdx G cyc H i0)
    (halast_att : AttIdx G cyc H alast)
    (hL7 : 7 ≤ L)
    (hpos_al : pos i0 alast = L - 3)
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (A : Arc G cyc H (cyc (cPred (cPred alast))) (cyc (cPred i0)))
    (B : Arc G cyc H (cyc (cSucc alast)) (cyc (cPred alast))) :
    False := by
  let cyc' : Fin L → V := fun j => cyc (-j)
  have hneg_cSucc : ∀ x : Fin L, cSucc (-x) = -cPred x := by
    intro x; apply Fin.ext; have hL : 3 ≤ L := hmax.1.1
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
          Nat.mod_eq_of_lt (by omega : L - (x.val - 1) < L)]
        omega
  have hneg_cPred : ∀ x : Fin L, cPred (-x) = -cSucc x := by
    intro x
    have h1 := hneg_cSucc (cSucc x)
    rw [cPred_cSucc] at h1
    have := congrArg cPred h1
    rw [cPred_cSucc] at this
    exact this.symm
  have hneg_inj : Function.Injective (Neg.neg : Fin L → Fin L) := fun _ _ h => by
    simpa using congrArg Neg.neg h
  have hmax' : IsLongestCycle G L cyc' := by
    refine ⟨⟨hmax.1.1, hmax.1.2.1.comp hneg_inj, fun j => ?_⟩, hmax.2⟩
    have hstep : cSucc (-cSucc j) = -j := by
      rw [hneg_cSucc, cPred_cSucc]
    have := hmax.1.2.2 (-cSucc j)
    simpa [cyc', hstep] using this.symm
  have hdisj' : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc' i := fun x hx i => hdisj x hx (-i)
  have hpos_neg : ∀ x y : Fin L, pos (-x) (-y) = fdist y x := by
    intro x y; have hL : 3 ≤ L := hmax.1.1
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
  have hpos_al' : pos (-i0) (-alast) = 3 := by
    rw [hpos_neg]
    have hsum : pos i0 alast + fdist alast i0 = L :=
      BJCompLemma6.fdist_add_fdist_eq (fun he => by
        have := congrArg (pos i0) he; rw [pos_self] at this; omega)
    omega
  have hCmem_iff : ∀ z : V, Cmem cyc' z ↔ Cmem cyc z := fun z =>
    ⟨fun ⟨i, hi⟩ => ⟨-i, hi⟩, fun ⟨i, hi⟩ => ⟨-i, by simpa [cyc'] using hi⟩⟩
  have lift_arc : ∀ {u v : V}, Arc G cyc H u v → Arc G cyc' H u v := fun X =>
    { p := X.p, isPath := X.isPath,
      interior := fun z hz hzu hzv =>
        ⟨fun hc => (X.interior z hz hzu hzv).1 ((hCmem_iff z).mp hc),
         (X.interior z hz hzu hzv).2⟩ }
  exact cone_false_of_u0w1_and_u1w0_arc hmax' hconn hdisj'
    (i0 := -i0) (a1 := -alast) (h := h)
    (by obtain ⟨x, hx, ha⟩ := hi0_att; exact ⟨x, hx, by simpa [cyc'] using ha⟩)
    (by obtain ⟨x, hx, ha⟩ := halast_att; exact ⟨x, hx, by simpa [cyc'] using ha⟩)
    hL7 hpos_al' hhH
    (by simpa [cyc'] using h0h)
    (by simpa [cyc'] using halh)
    (by have h1 : cyc' (cSucc (-i0)) = cyc (cPred i0) := by
          simp [cyc', hneg_cSucc]
        have h2 : cyc' (cSucc (cSucc (-alast))) = cyc (cPred (cPred alast)) := by
          simp [cyc', hneg_cSucc]
        rw [h1, h2]; exact lift_arc A.symm)
    (by have h1 : cyc' (cSucc (-alast)) = cyc (cPred alast) := by
          simp [cyc', hneg_cSucc]
        have h2 : cyc' (cPred (-alast)) = cyc (cSucc alast) := by
          simp [cyc', hneg_cPred]
        rw [h1, h2]; exact lift_arc B.symm)

end ProofGen.Conjecture199.BJLemmaVConeAllLTwoArcMirror
