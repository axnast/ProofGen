import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2AdjW1A1

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 4`, `L = 2r + 2`: Mirror `uprev ≁ alast` Kill (Module #214)

Exact mirror of **Module #210** (`BJLemmaVConeL2r2AdjW1A1`) under `cyc' t := cyc (-t)`
for the last two segments `(bprev, uprev, wprev, alast)` and `(alast, ulast, wlast, i0)`
(`pos i0 bprev = L - 6`, `pos i0 alast = L - 3`, **ALL `r ≥ 4`**, **ZERO `hsingle`**):

1. **`cone_not_adj_uprev_alast_of_wlast_bprev_and_ulast_wprev_arc`**:
   If `h ∈ H` joins `i0` and `alast`, `B : Arc (cPred alast) → (cSucc alast)`,
   and `wlast ~ bprev`, then **`¬ G.Adj (cyc (cSucc bprev)) (cyc alast)`**!
2. **`cone_L2r2_adj_segLast_not_uprev_alast_of_wlast_bprev_multi`**:
   Direct zero-`hsingle` corollary pairing **Module #198**
   (`cone_L2r2_forces_u1_w2_arc_of_segLast`) with the theorem above!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2AdjW1A1Mirror

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJLemmaVConeU0WArc
open ProofGen.Conjecture199.BJLemmaVConeL2r2AdjW1A1
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Zero-`hsingle`, ALL `r ≥ 4`, ALL `L ≥ 8` mirror of Module #210:**
`i0 ~ h`, `alast ~ h`, `pos i0 alast = L - 3`, `pos i0 bprev = L - 6`,
`B : Arc (cPred alast) → (cSucc alast)`, `wlast ~ bprev` ⇒
**`¬ G.Adj (cyc (cSucc bprev)) (cyc alast)`** (Module #214). -/
theorem cone_not_adj_uprev_alast_of_wlast_bprev_and_ulast_wprev_arc
    {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 bprev alast : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (hL8 : 8 ≤ L)
    (hpos_al : pos i0 alast = L - 3)
    (hpos_bp : pos i0 bprev = L - 6)
    (B : Arc G cyc H (cyc (cPred alast)) (cyc (cSucc alast)))
    (hwlast_bp : G.Adj (cyc (cPred i0)) (cyc bprev)) :
    ¬ G.Adj (cyc (cSucc bprev)) (cyc alast) := by
  let cyc' : Fin L → V := fun j => cyc (-j)
  have hL : 3 ≤ L := hmax.1.1
  have hneg_cSucc : ∀ x : Fin L, cSucc (-x) = -cPred x := by
    intro x; apply Fin.ext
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
  have hneg_cPred : ∀ x : Fin L, cPred (-x) = -cSucc x := by
    intro x; have := congrArg Neg.neg (hneg_cSucc (-x))
    simpa [neg_neg] using this.symm
  have hmax' : IsLongestCycle G L cyc' := by
    refine ⟨⟨hL, fun x y h => neg_injective (hmax.1.2.1 h), fun j => ?_⟩, hmax.2⟩
    have hc : cSucc (-cSucc j) = -j := by rw [hneg_cSucc, cPred_cSucc]
    exact (hc ▸ hmax.1.2.2 (-cSucc j)).symm
  have hpos_neg : ∀ x y : Fin L, pos (-x) (-y) = fdist y x := by
    intro x y; rw [pos, fdist, fdist, Fin.val_neg', Fin.val_neg']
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
    have hsum := fdist_add_fdist_eq (i := i0) (j := alast)
      (fun he => by rw [he, pos_self] at hpos_al; omega)
    change fdist i0 alast = L - 3 at hpos_al; omega
  have hpos_bp' : pos (-i0) (-bprev) = 6 := by
    rw [hpos_neg]
    have hsum := fdist_add_fdist_eq (i := i0) (j := bprev)
      (fun he => by rw [he, pos_self] at hpos_bp; omega)
    change fdist i0 bprev = L - 6 at hpos_bp; omega
  have hCmem_eq : ∀ z, Cmem cyc' z ↔ Cmem cyc z := fun z =>
    ⟨fun ⟨j, hj⟩ => ⟨-j, hj⟩, fun ⟨j, hj⟩ => ⟨-j, by simpa [cyc'] using hj⟩⟩
  let B' : Arc G cyc' H (cyc' (cSucc (-alast))) (cyc' (cPred (-alast))) :=
    { p := B.p.copy (by simp [cyc', hneg_cSucc, neg_neg]) (by simp [cyc', hneg_cPred, neg_neg])
      isPath := (Walk.isPath_copy _ _ _).mpr B.isPath
      interior := fun z hz h1 h2 => by
        rw [Walk.support_copy] at hz
        have h := B.interior z hz (by simpa [cyc', hneg_cSucc, neg_neg] using h1)
                                  (by simpa [cyc', hneg_cPred, neg_neg] using h2)
        exact ⟨fun hc => h.1 ((hCmem_eq z).mp hc), h.2⟩ }
  intro hadj
  exact cone_not_adj_w1_a1_of_u0_b1_and_u1_w0_arc hmax' (fun x hx j => hdisj x hx (-j)) hhH
    (by simpa [cyc', neg_neg] using h0h)
    (by simpa [cyc', neg_neg] using halh)
    hL8 hpos_al' hpos_bp' B'
    (by simpa [cyc', hneg_cSucc, neg_neg] using hwlast_bp)
    (by simpa [cyc', hneg_cPred, neg_neg] using hadj)

/-- **Zero-`hsingle`, ALL `r ≥ 4`, `L = 2r + 2` mirror corollary (Module #214):**
Pairs Module #198 (`cone_L2r2_forces_u1_w2_arc_of_segLast`) with
`cone_not_adj_uprev_alast_of_wlast_bprev_and_ulast_wprev_arc`! -/
theorem cone_L2r2_adj_segLast_not_uprev_alast_of_wlast_bprev_multi
    {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr4 : 4 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (htough : NotInK G)
    {i0 bprev alast : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hbp_att : AttIdx G cyc H bprev) (hal_att : AttIdx G cyc H alast)
    (hbp_ne : bprev ≠ i0) (hal_ne : alast ≠ i0)
    (hpos_al : pos i0 alast = L - 3)
    (hpos_bp : pos i0 bprev = L - 6)
    (hf3 : fdist bprev alast = 3)
    (huprev : cSucc bprev ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hulast : cPred (cPred i0) ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc bprev ≠ cPred (cPred i0))
    (hwprev : cPred alast ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred alast ≠ cPred i0)
    (hwlast_bp : G.Adj (cyc (cPred i0)) (cyc bprev)) :
    ¬ G.Adj (cyc (cSucc bprev)) (cyc alast) := by
  have hL : 3 ≤ L := hmax.1.1
  have hsucc_al : cSucc alast = cPred (cPred i0) := by
    apply pos_injective i0
    have h1 : pos i0 (cPred i0) = L - 1 := BJCompLemma5.pos_cPred_self hL i0
    have h2 : pos i0 (cPred (cPred i0)) = L - 2 := by
      have hne : i0 ≠ cPred i0 := fun he => by
        have := congrArg (pos i0) he; rw [pos_self, h1] at this; omega
      have := pos_cPred_of_ne (base := i0) (a := cPred i0) hne
      change pos i0 (cPred (cPred i0)) = L - 2; omega
    have hne_s : cSucc alast ≠ i0 := fun he => by
      have : alast = cPred i0 := by rw [← cPred_cSucc alast, he]
      have := congrArg (pos i0) this; omega
    rw [pos_cSucc_of_ne (base := i0) hne_s]; omega
  obtain ⟨B⟩ := cone_L2r2_forces_u1_w2_arc_of_segLast hmax hconn hdisj hHno hHne
    (by omega) hshort hL2r2 htough huniv hbp_att hal_att hbp_ne hal_ne
    hf3 (by omega) (by omega) huprev hulast hu_ne hwprev hwlast hw_ne
  exact cone_not_adj_uprev_alast_of_wlast_bprev_and_ulast_wprev_arc hmax hdisj hhH h0h halh
    (by omega) hpos_al hpos_bp (hsucc_al ▸ B.symm) hwlast_bp

end ProofGen.Conjecture199.BJLemmaVConeL2r2AdjW1A1Mirror
