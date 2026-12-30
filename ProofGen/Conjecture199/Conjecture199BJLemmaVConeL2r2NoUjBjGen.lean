import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoWjAjGen

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 8`: General Mirror `w_last ~ aj ⇒ ¬ (uj ~ bj)` (Module #239)

Exact mirror of **Module #238** (`cone_not_adj_wj_aj_of_u0_bj_and_uj_w0_arc`)
under cycle reversal `cyc' j := cyc (-j)`:

- **`cone_not_adj_uj_bj_of_wlast_aj_and_ulast_wj_arc`**:
  For **ALL `r ≥ 3`, ALL `L ≥ 8`**, ANY length-2 segment `(aj, uj, wj, bj)`
  (adjacent OR non-adjacent) with `fdist aj bj = 3`, `pos i0 aj < pos i0 bj ≤ L - 3`,
  `h ∈ H` joining `i0` and `alast` (`pos i0 alast = L - 3`),
  `B : Arc ulast → wj`, and `w_last ~ aj`, we get **`¬ G.Adj (cyc uj) (cyc bj)`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2NoUjBjGen

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJLemmaVConeL2r2NoWjAjGen
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact mirror of Module #238 under `cyc' j := cyc (-j)` (Module #239):**
`i0 ~ h`, `alast ~ h`, `pos i0 alast = L - 3`, `pos i0 bj ≤ L - 3`,
`fdist aj bj = 3`, `pos i0 aj < pos i0 bj`, `B : Arc ulast → wj`, `wlast ~ aj`
⇒ **`¬ G.Adj (cyc uj) (cyc bj)`**. -/
theorem cone_not_adj_uj_bj_of_wlast_aj_and_ulast_wj_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 alast aj bj : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (hL8 : 8 ≤ L)
    (hpos_al : pos i0 alast = L - 3)
    (hpos_bj_hi : pos i0 bj ≤ L - 3)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (haj_ne : aj ≠ i0)
    (B : Arc G cyc H (cyc (cSucc alast)) (cyc (cPred bj)))
    (hwlast_aj : G.Adj (cyc (cPred i0)) (cyc aj)) :
    ¬ G.Adj (cyc (cSucc aj)) (cyc bj) := by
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
  have hp_bj_pos : 0 < pos i0 bj := by omega
  have hpos_bj' : pos (-i0) (-bj) = L - pos i0 bj := by
    rw [hpos_neg]
    have hsum : pos i0 bj + fdist bj i0 = L :=
      BJCompLemma6.fdist_add_fdist_eq (fun he => by
        have := congrArg (pos i0) he; rw [pos_self] at this; omega)
    omega
  have hpos_aj_pos : 0 < pos i0 aj := by
    by_contra h0; push Not at h0
    exact haj_ne (pos_injective i0 (by rw [pos_self]; omega))
  have hpos_aj' : pos (-i0) (-aj) = L - pos i0 aj := by
    rw [hpos_neg]
    have hsum : pos i0 aj + fdist aj i0 = L :=
      BJCompLemma6.fdist_add_fdist_eq (fun he => by
        have := congrArg (pos i0) he; rw [pos_self] at this; omega)
    omega
  have hf3' : fdist (-bj) (-aj) = 3 := by
    change pos (-bj) (-aj) = 3
    rw [hpos_neg]; exact hf3
  have hord' : pos (-i0) (-bj) < pos (-i0) (-aj) := by omega
  have hCmem_iff : ∀ z : V, Cmem cyc' z ↔ Cmem cyc z := fun z =>
    ⟨fun ⟨i, hi⟩ => ⟨-i, hi⟩, fun ⟨i, hi⟩ => ⟨-i, by simpa [cyc'] using hi⟩⟩
  have lift_arc : ∀ {u v : V}, Arc G cyc H u v → Arc G cyc' H u v := fun X =>
    { p := X.p, isPath := X.isPath,
      interior := fun z hz hzu hzv =>
        ⟨fun hc => (X.interior z hz hzu hzv).1 ((hCmem_iff z).mp hc),
         (X.interior z hz hzu hzv).2⟩ }
  have hres := cone_not_adj_wj_aj_of_u0_bj_and_uj_w0_arc hmax' hdisj'
    (i0 := -i0) (a1 := -alast) (aj := -bj) (bj := -aj) (h := h)
    hhH
    (by simpa [cyc'] using h0h)
    (by simpa [cyc'] using halh)
    hL8 hpos_al' (by omega) hf3' hord'
    (by have h1 : cyc' (cSucc (-bj)) = cyc (cPred bj) := by simp [cyc', hneg_cSucc]
        have h2 : cyc' (cPred (-alast)) = cyc (cSucc alast) := by simp [cyc', hneg_cPred]
        rw [h1, h2]; exact lift_arc B.symm)
    (by have h1 : cyc' (cSucc (-i0)) = cyc (cPred i0) := by simp [cyc', hneg_cSucc]
        simpa [cyc', h1] using hwlast_aj)
  have h1 : cyc' (cPred (-aj)) = cyc (cSucc aj) := by simp [cyc', hneg_cPred]
  simpa [cyc', h1] using hres

end ProofGen.Conjecture199.BJLemmaVConeL2r2NoUjBjGen
