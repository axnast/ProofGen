import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2Force
import ProofGen.Conjecture199.Conjecture199BJLemmaVConePairMirror

/-!
# WOWII Conjecture 199 — All-`r` `L = 2r + 2` Adjacent-Segment `u0` Isolation (Module #134)

Glues Module #127 (`cone_L2r2_forces_u2_w1_of_seg0`), Module #123
(`cone_no_u0_adj_wj_of_len2`), and Module #131 (`cone_not_adj_u0_a1_of_w0_u1`)
for **ALL `r ≥ 3`** in `Cone G`, `L = 2r + 2`:

Suppose the two length-2 segments are adjacent at `i0`:
- Segment 0: `(i0, u0, w0, a1)` (`pos i0 a1 = 3`),
- Segment 1: `(a1, u1, w1, b1)` (`fdist a1 b1 = 3`, `pos i0 b1 = 6`).

Then:
1. **`cone_L2r2_adj_seg0_not_u0_a1`**: `w0 ~ u1` is forced by #127, so
   **`¬ G.Adj (cyc u0) (cyc a1)`** is forced by #131!
2. **`cone_L2r2_adj_seg0_u0_nbrs`**: under `hsingle`, EVERY neighbor of `cyc u0`
   lies in `{cyc w0} ∪ (Vatt \ {cyc a1})`!
3. **`cone_L2r2_adj_seg0_exists_other_att`**: if `cyc u0` has degree `≥ 3`, then
   there exists `k ∈ AttSet` with `k ≠ i0`, `k ≠ a1`, and `G.Adj (cyc u0) (cyc k)`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2Adj

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJLemmaVConeU0W
open ProofGen.Conjecture199.BJLemmaVConeL2r2Force
open ProofGen.Conjecture199.BJLemmaVConePairMirror
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`r` `L = 2r + 2` adjacent-segment obstruction (Module #134):**
If segment 0 is `(i0, u0, w0, a1)` and segment 1 is `(a1, u1, w1, b1)` in
`Cone G, L = 2r + 2` (`r ≥ 3`), then `w0 ~ u1` is forced by #127 and
`¬ G.Adj (cyc u0) (cyc a1)` follows immediately from #131. -/
theorem cone_L2r2_adj_seg0_not_u0_a1 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {i0 a1 b1 : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1) (hb1_att : AttIdx G cyc H b1)
    (ha1_ne : a1 ≠ i0) (hb1_ne : b1 ≠ i0)
    (hpos_a1 : pos i0 a1 = 3)
    (hf3 : fdist a1 b1 = 3)
    (hord : pos i0 a1 < pos i0 b1)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc a1)
    (hw0 : cSucc (cSucc i0) ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cSucc (cSucc i0) ≠ cPred b1) :
    ¬ G.Adj (cyc (cSucc i0)) (cyc a1) := by
  have hw0_u1 : G.Adj (cyc (cSucc a1)) (cyc (cSucc (cSucc i0))) :=
    cone_L2r2_forces_u2_w1_of_seg0 hmax hconn hdisj hHne (by omega) hshort hL2r2
      hsingle htough huniv ha1_att hb1_att ha1_ne hb1_ne hf3 hord (by omega)
      hu0 hu1 hu_ne hw0 hw1 hw_ne
  exact cone_not_adj_u0_a1_of_w0_u1 hmax hdisj (by omega) hhH h0h ha1h hpos_a1 hw0_u1.symm

/-- **All-`r` `L = 2r + 2` adjacent-segment `u0` neighbor containment (Module #134):**
Under the same hypotheses, EVERY neighbor of `cyc (cSucc i0)` lies in
`{cyc (cSucc (cSucc i0))} ∪ (Vatt \ {cyc a1})`. -/
theorem cone_L2r2_adj_seg0_u0_nbrs {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {i0 a1 b1 : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1) (hb1_att : AttIdx G cyc H b1)
    (ha1_ne : a1 ≠ i0) (hb1_ne : b1 ≠ i0)
    (hpos_a1 : pos i0 a1 = 3)
    (hf3 : fdist a1 b1 = 3)
    (hord : pos i0 a1 < pos i0 b1)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc a1)
    (hw0 : cSucc (cSucc i0) ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cSucc (cSucc i0) ≠ cPred b1)
    {y : V} (hadj : G.Adj (cyc (cSucc i0)) y) :
    y = cyc (cSucc (cSucc i0)) ∨ (y ∈ Vatt G cyc H ∧ y ≠ cyc a1) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hno_a1 : ¬ G.Adj (cyc (cSucc i0)) (cyc a1) :=
    cone_L2r2_adj_seg0_not_u0_a1 hmax hconn hdisj hHne hr3 hshort hL2r2 hsingle htough
      hhH h0h ha1h huniv ha1_att hb1_att ha1_ne hb1_ne hpos_a1 hf3 hord
      hu0 hu1 hu_ne hw0 hw1 hw_ne
  have hno_w1 : ¬ G.Adj (cyc (cSucc i0)) (cyc (cPred b1)) :=
    cone_no_u0_adj_wj_of_len2 hmax hconn hdisj huniv ha1_att hb1_att ha1_ne hb1_ne
      hf3 hord (by omega)
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hCcard : C.card = A.card := Finset.card_image_of_injective A
    ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
  have hid := ProofGen.Conjecture199.BJCompLemma13Cards.short_cycle_len_eq
    hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ C).card = 3 * A.card at hid
  change L = 2 * A.card + 2 at hL2r2
  have hCB_sdiff_card : (C \ B).card = 2 := by
    have := Finset.card_sdiff_add_card_inter C B
    rw [Finset.inter_comm] at this
    omega
  have hCB_eq : C \ B = {cSucc (cSucc i0), cPred b1} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hw0
      · rw [Finset.mem_singleton.mp hx']; exact hw1
    · rw [Finset.card_pair hw_ne, hCB_sdiff_card]
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  by_cases hyH : y ∈ H
  · exact absurd (false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hi0A) ⟨y, hyH, hadj⟩) id
  · obtain ⟨t, rfl⟩ := hsingle y hyH
    rcases cycle_vertex_classify hmax (by omega) hAtt t with
      htA | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
    · refine Or.inr ⟨mem_Vatt.mpr ⟨t, htA, rfl⟩, ?_⟩
      intro he; exact hno_a1 (he ▸ hadj)
    · exfalso
      have h1 : cyc (cSucc i0) ∈ USucc G cyc H := mem_USucc.mpr ⟨i0, mem_AttSet.mp hi0A, rfl⟩
      have h2 : cyc (cSucc c) ∈ USucc G cyc H := mem_USucc.mpr ⟨c, hnext.att_a, rfl⟩
      exact hU_indep h1 h2 (G.ne_of_adj hadj) hadj
    · have htC : cPred c' ∈ C := Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b)
      by_cases htB : cPred c' ∈ B
      · exfalso
        obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp htB
        have h1 : cyc (cSucc i0) ∈ USucc G cyc H := mem_USucc.mpr ⟨i0, mem_AttSet.mp hi0A, rfl⟩
        have h2 : cyc (cPred c') ∈ USucc G cyc H :=
          mem_USucc.mpr ⟨j, mem_AttSet.mp hj, congrArg cyc hEq⟩
        exact hU_indep h1 h2 (G.ne_of_adj hadj) hadj
      · have hmem : cPred c' ∈ ({cSucc (cSucc i0), cPred b1} : Finset (Fin L)) :=
          hCB_eq ▸ Finset.mem_sdiff.mpr ⟨htC, htB⟩
        rcases Finset.mem_insert.mp hmem with he | he
        · exact Or.inl (congrArg cyc he)
        · exact absurd ((Finset.mem_singleton.mp he) ▸ hadj) hno_w1
    · have h4 := hkin.1
      have h3 := hshort c c' hnext
      omega

/-- **All-`r` `L = 2r + 2` forced attachment edge for `u0` (Module #134):**
If `cyc (cSucc i0)` has at least `3` neighbors, it must be adjacent to some
attachment `k ∈ AttSet` distinct from both `i0` and `a1`. -/
theorem cone_L2r2_adj_seg0_exists_other_att {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {i0 a1 b1 : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1) (hb1_att : AttIdx G cyc H b1)
    (ha1_ne : a1 ≠ i0) (hb1_ne : b1 ≠ i0)
    (hpos_a1 : pos i0 a1 = 3)
    (hf3 : fdist a1 b1 = 3)
    (hord : pos i0 a1 < pos i0 b1)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc a1)
    (hw0 : cSucc (cSucc i0) ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cSucc (cSucc i0) ≠ cPred b1)
    (hdeg3 : ∃ S : Finset V, 3 ≤ S.card ∧ ∀ y ∈ S, G.Adj (cyc (cSucc i0)) y) :
    ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ k ≠ a1 ∧ G.Adj (cyc (cSucc i0)) (cyc k) := by
  classical
  obtain ⟨S, hScard, hS⟩ := hdeg3
  have hlt : ({cyc (cSucc (cSucc i0)), cyc i0} : Finset V).card < S.card := by
    have := Finset.card_le_two (a := cyc (cSucc (cSucc i0))) (b := cyc i0)
    omega
  obtain ⟨y, hyS, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hy_ne_w0 : y ≠ cyc (cSucc (cSucc i0)) := fun he => hy_not (by simp [he])
  have hy_ne_i0 : y ≠ cyc i0 := fun he => hy_not (by simp [he])
  have hadj := hS y hyS
  rcases cone_L2r2_adj_seg0_u0_nbrs hmax hconn hdisj hHne hr3 hshort hL2r2 hsingle htough
    hhH h0h ha1h hi0A huniv ha1_att hb1_att ha1_ne hb1_ne hpos_a1 hf3 hord
    hu0 hu1 hu_ne hw0 hw1 hw_ne hadj with hw | ⟨hV, hne_a1⟩
  · exact absurd hw hy_ne_w0
  · obtain ⟨k, hk, rfl⟩ := mem_Vatt.mp hV
    exact ⟨k, mem_AttSet.mpr hk, fun he => hy_ne_i0 (congrArg cyc he),
      fun he => hne_a1 (congrArg cyc he), hadj⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2Adj
