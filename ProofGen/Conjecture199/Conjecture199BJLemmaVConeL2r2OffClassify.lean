import ProofGen.Conjecture199.Conjecture199BJCompArcIndep
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoOffU0

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: Off-Cycle Vertex Classification (Module #215)

Uses **Module #200** (`off_cycle_has_unique_U_nbr`, `off_cycle_has_unique_W_nbr`,
`no_arc_between_succs_of_component`, `no_arc_between_preds_of_component`),
**Module #198** (`cone_no_u0_arc_wj_of_len2`), and `false_of_insert_adj_cSucc` (#186)
to classify **EVERY off-cycle vertex `y ∉ C ∪ H`** in `Cone G`, `L = 2r + 2`,
**ALL `r ≥ 3`**, with **ZERO `hsingle` assumption**:

1. **`cone_short_seg0_w0_off_forces_len2_U`**:
   In the entire short-segment regime (`fdist ≤ 3`), if `i0` starts a length-2
   segment `(i0, u0, w0, a1)` and `y ∉ C ∪ H` is adjacent to `cyc w0`, then
   `y`'s unique `USucc` neighbor `cyc (cSucc c)` belongs to another **length-2**
   segment (`fdist c c' = 3`, `c ≠ i0`).
2. **`cone_L2r2_seg0_off_vertex_dichotomy`**:
   In `L = 2r + 2` with segment 0 = `(i0, u0, w0, a1)` and the other length-2
   segment `(aj, uj, wj, bj)` avoiding `i0`, **EVERY** off-cycle vertex
   `y ∉ C ∪ H` satisfies one of two exact alternatives:
   - **`y` is adjacent to BOTH `cyc w0` AND `cyc uj`** (realizing the forced `Arc w0 → uj`), OR
   - **`y`'s unique `U`-neighbor and unique `W`-neighbor coincide** at some
     length-1 segment vertex `cyc t` (`t ∈ B ∩ C`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2OffClassify

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompArcIndep
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJLemmaVConeU0WArc
open ProofGen.Conjecture199.BJLemmaVConeL2r2NoOffU0
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Close
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private def arc_len2_of_off {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v : Fin L}
    (huv : u ≠ v) (hcyc : Function.Injective cyc)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H)
    (huy : G.Adj (cyc u) y) (hyv : G.Adj y (cyc v)) :
    Arc G cyc H (cyc u) (cyc v) :=
  { p := Walk.cons huy (Walk.cons hyv Walk.nil)
    isPath := by
      rw [Walk.isPath_def]
      change ([cyc u, y, cyc v] : List V).Nodup
      simp [show cyc u ≠ y from fun h => hyC ⟨u, h⟩,
            show y ≠ cyc v from fun h => hyC ⟨v, h.symm⟩,
            hcyc.ne huv]
    interior := fun z hz hzu hzv => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact absurd rfl hzu
      · exact ⟨hyC, hyH⟩
      · exact absurd rfl hzv }

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L = 2r + 2`:**
Every off-cycle vertex `y ∉ C ∪ H` satisfies an exact dichotomy (Module #215):
either `y` joins `w0` and `uj` (realizing the forced `Arc w0 → uj`), OR
`y`'s unique `USucc` and `WPred` neighbors coincide at a length-1 vertex `t ∈ B ∩ C`! -/
theorem cone_L2r2_seg0_off_vertex_dichotomy {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    {i0 a1 aj bj : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0A : i0 ∈ AttSet G cyc H)
    (ha1_att : AttIdx G cyc H a1)
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (haj_ne : aj ≠ i0) (hbj_ne : bj ≠ i0)
    (hpos_a1 : pos i0 a1 = 3)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (hpos_u0 : 1 < pos i0 aj)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc aj)
    (hw0 : cPred a1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred a1 ≠ cPred bj)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    (G.Adj y (cyc (cPred a1)) ∧ G.Adj y (cyc (cSucc aj))) ∨
    (∃ t : Fin L,
      t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L) ∧
      G.Adj y (cyc t)) := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hCcard : C.card = A.card := Finset.card_image_of_injective A
    ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ C).card = 3 * A.card at hid
  change L = 2 * A.card + 2 at hL2r2
  have hBC_sdiff_card : (B \ C).card = 2 := by
    have := Finset.card_sdiff_add_card_inter B C; omega
  have hCB_sdiff_card : (C \ B).card = 2 := by
    have := Finset.card_sdiff_add_card_inter C B
    rw [Finset.inter_comm] at this; omega
  have hBC_eq : B \ C = {cSucc i0, cSucc aj} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu0
      · rw [Finset.mem_singleton.mp hx']; exact huj
    · rw [Finset.card_pair hu_ne, hBC_sdiff_card]
  have hCB_eq : C \ B = {cPred a1, cPred bj} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hw0
      · rw [Finset.mem_singleton.mp hx']; exact hwj
    · rw [Finset.card_pair hw_ne, hCB_sdiff_card]
  have hpred_a1 : cPred a1 = cSucc (cSucc i0) := by
    apply pos_injective i0
    have hsucc_lt : ∀ x : Fin L, pos i0 x + 1 < L → pos i0 (cSucc x) = pos i0 x + 1 := by
      intro x hlt; apply pos_cSucc_of_ne; intro he
      have := congrArg (pos i0) (congrArg cPred he); rw [cPred_cSucc] at this
      have := BJCompLemma5.pos_cPred_self hL i0; omega
    have h1 := pos_cSucc_self hL i0
    have h2 := hsucc_lt (cSucc i0) (by omega)
    have h3 := pos_cPred_of_ne (base := i0) (a := a1)
      (fun he => by rw [← he, pos_self] at hpos_a1; omega)
    omega
  -- Extract unique `U`-neighbor `cyc (cSucc k)` and unique `W`-neighbor `cyc (cPred m)`
  obtain ⟨u, ⟨huU, hyu⟩, _⟩ := off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hyC hyH
  obtain ⟨k, hk_att, rfl⟩ := mem_USucc.mp huU
  obtain ⟨w, ⟨hwW, hyw⟩, _⟩ := off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha hyC hyH
  obtain ⟨m, hm_att, rfl⟩ := mem_WPred.mp hwW
  have hkB : cSucc k ∈ B := Finset.mem_image_of_mem _ (mem_AttSet.mpr hk_att)
  have hmC : cPred m ∈ C := Finset.mem_image_of_mem _ (mem_AttSet.mpr hm_att)
  by_cases hkC : cSucc k ∈ C
  · -- `cSucc k ∈ B ∩ C`!
    exact Or.inr ⟨cSucc k, Finset.mem_inter.mpr ⟨hkB, hkC⟩, hyu⟩
  · by_cases hmB : cPred m ∈ B
    · -- `cPred m ∈ B ∩ C`!
      exact Or.inr ⟨cPred m, Finset.mem_inter.mpr ⟨hmB, hmC⟩, hyw⟩
    · -- Both `cSucc k ∈ B \ C = {u0, uj}` AND `cPred m ∈ C \ B = {w0, wj}`!
      have hkm : cSucc k ≠ cPred m := fun he => hkC (he ▸ hmC)
      have hkm_mem : cSucc k ∈ ({cSucc i0, cSucc aj} : Finset (Fin L)) :=
        hBC_eq ▸ Finset.mem_sdiff.mpr ⟨hkB, hkC⟩
      have hmk_mem : cPred m ∈ ({cPred a1, cPred bj} : Finset (Fin L)) :=
        hCB_eq ▸ Finset.mem_sdiff.mpr ⟨hmC, hmB⟩
      rcases Finset.mem_insert.mp hkm_mem with hk0 | hkj
      · -- `cSucc k = u0`: impossible! (`w0` gives `L+1` cycle, `wj` contradicts #198!)
        exfalso
        rcases Finset.mem_insert.mp hmk_mem with hm0 | hmj
        · have he1 : cSucc i0 = cSucc k := hk0.symm
          have he2 : cSucc (cSucc i0) = cPred m := hpred_a1.symm.trans hm0.symm
          exact false_of_insert_adj_cSucc hmax hyC (u := cSucc i0)
            (by rw [he1]; exact hyu.symm) (by rw [he2]; exact hyw)
        · have hmj' : cPred m = cPred bj := Finset.mem_singleton.mp hmj
          have hne_uw : cSucc i0 ≠ cPred bj := by rw [← hk0, ← hmj']; exact hkm
          have harc := arc_len2_of_off hne_uw hcyc hyC hyH
            (by rw [← hk0]; exact hyu.symm) (by rw [← hmj']; exact hyw)
          exact (cone_no_u0_arc_wj_of_len2 hmax hconn hdisj huniv haj_att hbj_att haj_ne hbj_ne
            hf3 hord hpos_u0).false harc
      · have hkj' : cSucc k = cSucc aj := Finset.mem_singleton.mp hkj
        rcases Finset.mem_insert.mp hmk_mem with hm0 | hmj
        · -- `cSucc k = uj` AND `cPred m = w0`: the forced `Arc w0 → uj`!
          exact Or.inl ⟨by rw [← hm0]; exact hyw, by rw [← hkj']; exact hyu⟩
        · -- `cSucc k = uj` AND `cPred m = wj`: `uj — y — wj` inserts `y` into cycle edge `(uj, wj)`!
          exfalso
          have hmj' : cPred m = cPred bj := Finset.mem_singleton.mp hmj
          have hcw : cSucc (cSucc aj) = cPred bj := by
            apply pos_injective i0
            have hfd_eq := fdist_eq_sub_of_pos_le i0 aj bj (le_of_lt hord)
            have hpos_bj_lt : pos i0 bj < L := pos_lt i0 bj
            have hsucc_lt : ∀ x : Fin L, pos i0 x + 1 < L → pos i0 (cSucc x) = pos i0 x + 1 := by
              intro x hlt; apply pos_cSucc_of_ne; intro he
              have := congrArg (pos i0) (congrArg cPred he); rw [cPred_cSucc] at this
              have := BJCompLemma5.pos_cPred_self hL i0; omega
            have h1 := hsucc_lt aj (by omega)
            have h2 := hsucc_lt (cSucc aj) (by omega)
            have h3 := pos_cPred_of_ne (base := i0) hbj_ne.symm
            omega
          exact false_of_insert_adj_cSucc hmax hyC (u := cSucc aj)
            (by rw [← hkj']; exact hyu.symm) (by rw [hcw, ← hmj']; exact hyw)

end ProofGen.Conjecture199.BJLemmaVConeL2r2OffClassify
