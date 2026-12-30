import ProofGen.Conjecture199.Conjecture199BJLemmaVConeWLastIso

/-!
# WOWII Conjecture 199 — Two-Sided All-`r` Isolation Package in `Cone G` (Module #129)

Combines Modules #126 (`cone_u0_nbrs_in_Vatt_or_w0`) and #128
(`cone_w_last_no_other_U_of_all_len2`) into a **single all-`r` (`r ≥ 3`,
`L = 3r`) two-sided neighbor containment theorem** for `Cone G`:

1. **`cone_w_last_nbrs_in_Vatt_or_u_last`**:
   Under `hsingle`, every neighbor of `cyc (cPred i0)` lies in
   `insert (cyc (cPred (cPred i0))) (Vatt G cyc H)`!

2. **`cone_both_neighbors_isolated_all_len2`**:
   Packages **both** bounds together:
   - every neighbor of `cyc (cSucc i0)` lies in `{cyc (cSucc (cSucc i0))} ∪ Vatt`, AND
   - every neighbor of `cyc (cPred i0)` lies in `{cyc (cPred (cPred i0))} ∪ Vatt`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeBothIso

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
open ProofGen.Conjecture199.BJLemmaVConeWLastIso
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`r` neighbor containment for `w_last = cPred i0` in `Cone G` (Module #129):**
Under `hsingle`, every neighbor of `cyc (cPred i0)` lies in
`insert (cyc (cPred (cPred i0))) (Vatt G cyc H)`. -/
theorem cone_w_last_nbrs_in_Vatt_or_u_last {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    {i0 : Fin L}
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hall3 : ∀ a c : Fin L, IsNextAtt G cyc H a c → fdist a c = 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    {y : V} (hadj : G.Adj (cyc (cPred i0)) y) :
    y = cyc (cPred (cPred i0)) ∨ y ∈ Vatt G cyc H := by
  classical
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  by_cases hyH : y ∈ H
  · have hpred : AttIdx G cyc H (cPred i0) := ⟨y, hyH, hadj⟩
    exact absurd (false_of_att_consec hmax hconn hdisj hpred
      (by rw [cSucc_cPred]; exact mem_AttSet.mp hi0A)) id
  · obtain ⟨t, rfl⟩ := hsingle y hyH
    rcases cycle_vertex_classify hmax (by omega) hAtt t with
      htA | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
    · exact Or.inr (mem_Vatt.mpr ⟨t, htA, rfl⟩)
    · by_cases hu : cSucc c = cPred (cPred i0)
      · exact Or.inl (congrArg cyc hu)
      · exact absurd hadj (cone_w_last_no_other_U_of_all_len2 hmax hconn hdisj hr3 hi0A
          (mem_AttSet.mpr hnext.att_a) huniv hall3 hu)
    · exfalso
      have h1 : cyc (cPred i0) ∈ WPred G cyc H := mem_WPred.mpr ⟨i0, mem_AttSet.mp hi0A, rfl⟩
      have h2 : cyc (cPred c') ∈ WPred G cyc H := mem_WPred.mpr ⟨c', hnext.att_b, rfl⟩
      exact hW_indep h1 h2 (G.ne_of_adj hadj) hadj
    · have h4 := hkin.1
      have h3 := hall3 c c' hnext
      omega

/-- **Two-sided all-`r` neighbor containment package (Module #129):**
Both `cyc (cSucc i0)` and `cyc (cPred i0)` have zero cross-edges in `G - Vatt`
to any other segment for ALL `r ≥ 3`, `L = 3r`. -/
theorem cone_both_neighbors_isolated_all_len2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    {i0 : Fin L}
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hall3 : ∀ a c : Fin L, IsNextAtt G cyc H a c → fdist a c = 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y) :
    (∀ y : V, G.Adj (cyc (cSucc i0)) y →
      y = cyc (cSucc (cSucc i0)) ∨ y ∈ Vatt G cyc H) ∧
    (∀ y : V, G.Adj (cyc (cPred i0)) y →
      y = cyc (cPred (cPred i0)) ∨ y ∈ Vatt G cyc H) :=
  ⟨fun _ h => cone_u0_nbrs_in_Vatt_or_w0 hmax hconn hdisj hr3 hi0A huniv hall3 hsingle h,
   fun _ h => cone_w_last_nbrs_in_Vatt_or_u_last hmax hconn hdisj hr3 hi0A huniv hall3 hsingle h⟩

end ProofGen.Conjecture199.BJLemmaVConeBothIso