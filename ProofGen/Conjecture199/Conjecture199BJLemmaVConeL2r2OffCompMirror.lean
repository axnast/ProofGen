import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2OffComp
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2OffClassify

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: `segLast` Off-Cycle Component Classification (Module #219)

Exact mirror of **Module #218** (`BJLemmaVConeL2r2OffComp`) for the last segment
`(alast, ulast, wlast, i0)` and another length-2 segment `(aj, uj, wj, bj)`
avoiding `i0` in `L = 2r + 2`, **ALL `r ≥ 3`**, **ZERO `hsingle` assumption**:

1. **`cone_L2r2_segLast_walk_type1`**:
   If `y1` is adjacent to `cyc (cSucc alast)` (`ulast`) and `cyc (cPred bj)` (`wj`),
   every `y2` reachable from `y1` in `G - (C ∪ H)` is adjacent to **BOTH**
   `cyc (cSucc alast)` and `cyc (cPred bj)` and to **NO** length-1 vertex
   `cyc t` (`t ∈ B ∩ C`)!
2. **`cone_L2r2_segLast_walk_type2`**:
   If `y1` is adjacent to a length-1 vertex `cyc t` (`t ∈ B ∩ C`), every `y2`
   reachable from `y1` in `G - (C ∪ H)` is adjacent to that **exact same**
   `cyc t`, and to **neither** `cyc (cSucc alast)` nor `cyc (cPred bj)`!
3. **`cone_L2r2_segLast_off_vertex_dichotomy`**:
   Exact direct mirror of Module #215 (`cone_L2r2_seg0_off_vertex_dichotomy`).
4. **`cone_L2r2_segLast_off_walk_same_type`**:
   Every off-cycle walk in `G - (C ∪ H)` preserves the exact Type I / Type II
   class for the `segLast` configuration!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2OffCompMirror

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
open ProofGen.Conjecture199.BJCompArcCompUW
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJLemmaVConeU0WArc
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Close
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma mem_USucc_of_mem_image' {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {x : Fin L}
    (hx : x ∈ (AttSet G cyc H).image (@cSucc L)) :
    cyc x ∈ USucc G cyc H := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  exact mem_USucc.mpr ⟨a, mem_AttSet.mp ha, rfl⟩

private lemma mem_WPred_of_mem_image' {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {x : Fin L}
    (hx : x ∈ (AttSet G cyc H).image (@cPred L)) :
    cyc x ∈ WPred G cyc H := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  exact mem_WPred.mpr ⟨a, mem_AttSet.mp ha, rfl⟩

private def arc_len2_of_off' {G : SimpleGraph V} {L : ℕ}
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

/-- **Type I closure for `segLast` along off-cycle walks (Module #219).** -/
theorem cone_L2r2_segLast_walk_type1 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {alast bj : Fin L}
    (hulast : cSucc alast ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    {y1 y2 : V} (p : G.Walk y1 y2)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H)
    (hy1u : G.Adj y1 (cyc (cSucc alast))) (hy1w : G.Adj y1 (cyc (cPred bj))) :
    G.Adj y2 (cyc (cSucc alast)) ∧ G.Adj y2 (cyc (cPred bj)) ∧
    ∀ t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L),
      ¬ G.Adj y2 (cyc t) := by
  have hy2 := hoff y2 (Walk.end_mem_support p)
  have huU : cyc (cSucc alast) ∈ USucc G cyc H := mem_USucc_of_mem_image' (Finset.mem_sdiff.mp hulast).1
  have hwW : cyc (cPred bj) ∈ WPred G cyc H := mem_WPred_of_mem_image' (Finset.mem_sdiff.mp hwj).1
  obtain ⟨u2, ⟨hu2U, hy2u⟩, _⟩ :=
    off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hy2.1 hy2.2
  obtain ⟨w2, ⟨hw2W, hy2w⟩, _⟩ :=
    off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha hy2.1 hy2.2
  have heu : cyc (cSucc alast) = u2 :=
    walk_off_same_U_nbr hmax hconn hdisj hHno hHne halpha p hoff huU hu2U hy1u hy2u
  have hew : cyc (cPred bj) = w2 :=
    walk_off_same_W_nbr hmax hconn hdisj hHno hHne halpha p hoff hwW hw2W hy1w hy2w
  refine ⟨heu.symm ▸ hy2u, hew.symm ▸ hy2w, fun t ht h2t => ?_⟩
  have htU : cyc t ∈ USucc G cyc H := mem_USucc_of_mem_image' (Finset.mem_inter.mp ht).1
  have he := walk_off_same_U_nbr hmax hconn hdisj hHno hHne halpha p hoff huU htU hy1u h2t
  have hteq : t = cSucc alast := hmax.1.2.1 he.symm
  exact (Finset.mem_sdiff.mp hulast).2 (hteq ▸ (Finset.mem_inter.mp ht).2)

/-- **Type II closure for `segLast` along off-cycle walks (Module #219).** -/
theorem cone_L2r2_segLast_walk_type2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {alast bj t : Fin L}
    (hulast : cSucc alast ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (ht : t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L))
    {y1 y2 : V} (p : G.Walk y1 y2)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H)
    (hy1t : G.Adj y1 (cyc t)) :
    G.Adj y2 (cyc t) ∧ ¬ G.Adj y2 (cyc (cSucc alast)) ∧ ¬ G.Adj y2 (cyc (cPred bj)) := by
  have hy2 := hoff y2 (Walk.end_mem_support p)
  have htU : cyc t ∈ USucc G cyc H := mem_USucc_of_mem_image' (Finset.mem_inter.mp ht).1
  have htW : cyc t ∈ WPred G cyc H := mem_WPred_of_mem_image' (Finset.mem_inter.mp ht).2
  obtain ⟨u2, ⟨hu2U, hy2u⟩, _⟩ :=
    off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hy2.1 hy2.2
  have heu : cyc t = u2 :=
    walk_off_same_U_nbr hmax hconn hdisj hHno hHne halpha p hoff htU hu2U hy1t hy2u
  refine ⟨heu.symm ▸ hy2u, fun h2u => ?_, fun h2w => ?_⟩
  · have huU : cyc (cSucc alast) ∈ USucc G cyc H := mem_USucc_of_mem_image' (Finset.mem_sdiff.mp hulast).1
    have he := walk_off_same_U_nbr hmax hconn hdisj hHno hHne halpha p hoff htU huU hy1t h2u
    have hteq : t = cSucc alast := hmax.1.2.1 he
    exact (Finset.mem_sdiff.mp hulast).2 (hteq ▸ (Finset.mem_inter.mp ht).2)
  · have hwW : cyc (cPred bj) ∈ WPred G cyc H := mem_WPred_of_mem_image' (Finset.mem_sdiff.mp hwj).1
    have he := walk_off_same_W_nbr hmax hconn hdisj hHno hHne halpha p hoff htW hwW hy1t h2w
    have hteq : t = cPred bj := hmax.1.2.1 he
    exact (Finset.mem_sdiff.mp hwj).2 (hteq ▸ (Finset.mem_inter.mp ht).1)

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L = 2r + 2`:**
Direct mirror of Module #215 (`cone_L2r2_seg0_off_vertex_dichotomy`) for
`segLast = (alast, ulast, wlast, i0)` (Module #219). -/
theorem cone_L2r2_segLast_off_vertex_dichotomy {G : SimpleGraph V} {L : ℕ}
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
    {i0 alast aj bj : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (haj_ne : aj ≠ i0) (hbj_ne : bj ≠ i0)
    (hpos_al : pos i0 alast = L - 3)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (hpos_wlast : pos i0 bj < L - 1)
    (hulast : cSucc alast ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc alast ≠ cSucc aj)
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred bj)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    (G.Adj y (cyc (cSucc alast)) ∧ G.Adj y (cyc (cPred bj))) ∨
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
  have hBC_eq : B \ C = {cSucc alast, cSucc aj} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hulast
      · rw [Finset.mem_singleton.mp hx']; exact huj
    · rw [Finset.card_pair hu_ne, hBC_sdiff_card]
  have hCB_eq : C \ B = {cPred i0, cPred bj} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hwlast
      · rw [Finset.mem_singleton.mp hx']; exact hwj
    · rw [Finset.card_pair hw_ne, hCB_sdiff_card]
  have hsucc_lt : ∀ x : Fin L, pos i0 x + 1 < L → pos i0 (cSucc x) = pos i0 x + 1 := by
    intro x hlt; apply pos_cSucc_of_ne; intro he
    have := congrArg (pos i0) (congrArg cPred he); rw [cPred_cSucc] at this
    have := BJCompLemma5.pos_cPred_self hL i0; omega
  have hsucc_ulast : cSucc (cSucc alast) = cPred i0 := by
    apply pos_injective i0
    have h1 := hsucc_lt alast (by omega)
    have h2 := hsucc_lt (cSucc alast) (by omega)
    have h3 := BJCompLemma5.pos_cPred_self hL i0
    omega
  obtain ⟨u, ⟨huU, hyu⟩, _⟩ := off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hyC hyH
  obtain ⟨k, hk_att, rfl⟩ := mem_USucc.mp huU
  obtain ⟨w, ⟨hwW, hyw⟩, _⟩ := off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha hyC hyH
  obtain ⟨m, hm_att, rfl⟩ := mem_WPred.mp hwW
  have hkB : cSucc k ∈ B := Finset.mem_image_of_mem _ (mem_AttSet.mpr hk_att)
  have hmC : cPred m ∈ C := Finset.mem_image_of_mem _ (mem_AttSet.mpr hm_att)
  by_cases hkC : cSucc k ∈ C
  · exact Or.inr ⟨cSucc k, Finset.mem_inter.mpr ⟨hkB, hkC⟩, hyu⟩
  · by_cases hmB : cPred m ∈ B
    · exact Or.inr ⟨cPred m, Finset.mem_inter.mpr ⟨hmB, hmC⟩, hyw⟩
    · have hkm : cSucc k ≠ cPred m := fun he => hkC (he ▸ hmC)
      have hkm_mem : cSucc k ∈ ({cSucc alast, cSucc aj} : Finset (Fin L)) :=
        hBC_eq ▸ Finset.mem_sdiff.mpr ⟨hkB, hkC⟩
      have hmk_mem : cPred m ∈ ({cPred i0, cPred bj} : Finset (Fin L)) :=
        hCB_eq ▸ Finset.mem_sdiff.mpr ⟨hmC, hmB⟩
      rcases Finset.mem_insert.mp hkm_mem with hkl | hkj
      · rcases Finset.mem_insert.mp hmk_mem with hml | hmj
        · exfalso
          exact false_of_insert_adj_cSucc hmax hyC (u := cSucc alast)
            (by rw [← hkl]; exact hyu.symm) (by rw [hsucc_ulast, ← hml]; exact hyw)
        · have hmj' : cPred m = cPred bj := Finset.mem_singleton.mp hmj
          exact Or.inl ⟨by rw [← hkl]; exact hyu, by rw [← hmj']; exact hyw⟩
      · have hkj' : cSucc k = cSucc aj := Finset.mem_singleton.mp hkj
        rcases Finset.mem_insert.mp hmk_mem with hml | hmj
        · exfalso
          have hne_uw : cSucc aj ≠ cPred i0 := by rw [← hkj', ← hml]; exact hkm
          have harc := arc_len2_of_off' hne_uw.symm hcyc hyC hyH
            (by rw [← hml]; exact hyw.symm) (by rw [← hkj']; exact hyu)
          exact (cone_no_w0_arc_uj_of_len2 hmax hconn hdisj huniv haj_att hbj_att haj_ne hbj_ne
            hf3 hord hpos_wlast).false harc
        · exfalso
          have hmj' : cPred m = cPred bj := Finset.mem_singleton.mp hmj
          have hcw : cSucc (cSucc aj) = cPred bj := by
            apply pos_injective i0
            have hfd_eq := fdist_eq_sub_of_pos_le i0 aj bj (le_of_lt hord)
            have hpos_bj_lt : pos i0 bj < L := pos_lt i0 bj
            have h1 := hsucc_lt aj (by omega)
            have h2 := hsucc_lt (cSucc aj) (by omega)
            have h3 := pos_cPred_of_ne (base := i0) hbj_ne.symm
            omega
          exact false_of_insert_adj_cSucc hmax hyC (u := cSucc aj)
            (by rw [← hkj']; exact hyu.symm) (by rw [hcw, ← hmj']; exact hyw)

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L = 2r + 2`:**
Every connected component of `G - (C ∪ H)` is uniformly either Type I or Type II
for the `segLast` configuration (Module #219). -/
theorem cone_L2r2_segLast_off_walk_same_type {G : SimpleGraph V} {L : ℕ}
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
    {i0 alast aj bj : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (haj_ne : aj ≠ i0) (hbj_ne : bj ≠ i0)
    (hpos_al : pos i0 alast = L - 3)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (hpos_wlast : pos i0 bj < L - 1)
    (hulast : cSucc alast ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc alast ≠ cSucc aj)
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred bj)
    {y1 y2 : V} (p : G.Walk y1 y2)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H) :
    (G.Adj y1 (cyc (cSucc alast)) ∧ G.Adj y1 (cyc (cPred bj)) ∧
     G.Adj y2 (cyc (cSucc alast)) ∧ G.Adj y2 (cyc (cPred bj)) ∧
     ∀ t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L),
       ¬ G.Adj y2 (cyc t)) ∨
    (∃ t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L),
      G.Adj y1 (cyc t) ∧ G.Adj y2 (cyc t) ∧
      ¬ G.Adj y2 (cyc (cSucc alast)) ∧ ¬ G.Adj y2 (cyc (cPred bj))) := by
  have hy1 := hoff y1 (Walk.start_mem_support p)
  rcases cone_L2r2_segLast_off_vertex_dichotomy hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2
    huniv haj_att hbj_att haj_ne hbj_ne hpos_al hf3 hord hpos_wlast
    hulast huj hu_ne hwlast hwj hw_ne hy1.1 hy1.2 with ⟨h1u, h1w⟩ | ⟨t, ht, h1t⟩
  · have h2 := cone_L2r2_segLast_walk_type1 hmax hconn hdisj hHno hHne halpha hulast hwj p hoff h1u h1w
    exact Or.inl ⟨h1u, h1w, h2⟩
  · have h2 := cone_L2r2_segLast_walk_type2 hmax hconn hdisj hHno hHne halpha hulast hwj ht p hoff h1t
    exact Or.inr ⟨t, ht, h1t, h2⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2OffCompMirror
