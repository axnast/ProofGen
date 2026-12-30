import ProofGen.Conjecture199.Conjecture199BJCompArcCompUW
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortIsoMulti
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortIsoMirror

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ∈ [2r + 2, 3r]`: Unified Off-Cycle Component Structure (Module #221)

Unifies the off-cycle structure of **Modules #215, #217, #218, #219, #220** into
the **ENTIRE short-segment regime (`∀ a c, IsNextAtt a c → fdist a c ≤ 3`)**, for
**ALL `r ≥ 3`**, **ALL `L ∈ [2r + 2, 3r]`**, with **ZERO `hsingle` assumption**:

1. **`cone_short_off_vertex_dichotomy`**:
   Given a universal attachment `i0` with `fdist i0 a1 = 3` (so `u0 = cSucc i0` has
   no off-cycle neighbor by #203) and `fdist alast i0 = 3` (so `wlast = cPred i0`
   has no off-cycle neighbor by #204), **EVERY** off-cycle vertex `y ∉ C ∪ H`
   satisfies one of two exact alternatives:
   - **Type II:** `y` is adjacent to a length-1 vertex `cyc t` (`t ∈ B ∩ C`), OR
   - **Type I:** `y` joins `cyc (cSucc a)` (`∈ B \ C`, `a ≠ i0`) and
     `cyc (cPred b)` (`∈ C \ B`, `b ≠ i0`) from two **distinct** length-2 segments
     (`fdist a c = 3`, `fdist c' b = 3`, `a ≠ c'`), realizing a forced
     `Arc (cyc (cSucc a)) (cyc (cPred b))`!
2. **`cone_short_off_walk_dichotomy`**:
   Lifts `cone_short_off_vertex_dichotomy` via **Module #216**
   (`walk_off_same_U_nbr`, `walk_off_same_W_nbr`) to **entire connected components
   of `G - (C ∪ H)`** — both endpoints share the exact same unique `USucc` and
   `WPred` neighbors and the exact same Type I / Type II class!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeShortOffComp

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompAttach
open ProofGen.Conjecture199.BJCompArcIndep
open ProofGen.Conjecture199.BJCompArcCompUW
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMulti
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMirror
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

private lemma fdist_three_of_sdiff_BC {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hshort : ∀ x z : Fin L, IsNextAtt G cyc H x z → fdist x z ≤ 3)
    {a c : Fin L} (hnext : IsNextAtt G cyc H a c)
    (hnotC : cSucc a ∉ (AttSet G cyc H).image (@cPred L)) :
    fdist a c = 3 := by
  have hL : 3 ≤ L := hmax.1.1
  have hge2 : 2 ≤ fdist a c := hnext.fdist_ge_two hmax hconn hdisj
  have hle3 : fdist a c ≤ 3 := hshort a c hnext
  by_contra hne3
  have hfd2 : fdist a c = 2 := by omega
  have heq : cSucc a = cPred c := by
    apply pos_injective a
    rw [pos_cSucc_self hL a, pos_cPred_of_ne (base := a) hnext.ne]
    change 1 = fdist a c - 1; omega
  exact hnotC (heq ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b))

private lemma fdist_three_of_sdiff_CB {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hshort : ∀ x z : Fin L, IsNextAtt G cyc H x z → fdist x z ≤ 3)
    {c' b : Fin L} (hnext : IsNextAtt G cyc H c' b)
    (hnotB : cPred b ∉ (AttSet G cyc H).image (@cSucc L)) :
    fdist c' b = 3 := by
  have hL : 3 ≤ L := hmax.1.1
  have hge2 : 2 ≤ fdist c' b := hnext.fdist_ge_two hmax hconn hdisj
  have hle3 : fdist c' b ≤ 3 := hshort c' b hnext
  by_contra hne3
  have hfd2 : fdist c' b = 2 := by omega
  have heq : cPred b = cSucc c' := by
    apply pos_injective c'
    rw [pos_cPred_of_ne (base := c') hnext.ne, pos_cSucc_self hL c']
    change fdist c' b - 1 = 1; omega
  exact hnotB (heq ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_a))

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ∈ [2r + 2, 3r]`:**
Unified off-cycle vertex dichotomy for the **entire** short-segment regime
(Module #221). -/
theorem cone_short_off_vertex_dichotomy {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x z : Fin L, IsNextAtt G cyc H x z → fdist x z ≤ 3)
    {i0 a1 alast : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hseg0_no_off : fdist i0 a1 = 3 → ∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cSucc i0)) y)
    (hsegLast_no_off : fdist alast i0 = 3 → ∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cPred i0)) y)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    (∃ t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L),
      G.Adj y (cyc t)) ∨
    (∃ a b c c' : Fin L,
      IsNextAtt G cyc H a c ∧ IsNextAtt G cyc H c' b ∧
      fdist a c = 3 ∧ fdist c' b = 3 ∧
      cSucc a ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L) ∧
      cPred b ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L) ∧
      a ≠ i0 ∧ b ≠ i0 ∧ a ≠ c' ∧
      G.Adj y (cyc (cSucc a)) ∧ G.Adj y (cyc (cPred b)) ∧
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))) := by
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let B := (AttSet G cyc H).image (@cSucc L)
  let C := (AttSet G cyc H).image (@cPred L)
  obtain ⟨u, ⟨huU, hyu⟩, _⟩ := off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hyC hyH
  obtain ⟨a, ha_att, rfl⟩ := mem_USucc.mp huU
  obtain ⟨w, ⟨hwW, hyw⟩, _⟩ := off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha hyC hyH
  obtain ⟨b, hb_att, rfl⟩ := mem_WPred.mp hwW
  have haB : cSucc a ∈ B := Finset.mem_image_of_mem _ (mem_AttSet.mpr ha_att)
  have hbC : cPred b ∈ C := Finset.mem_image_of_mem _ (mem_AttSet.mpr hb_att)
  by_cases haC : cSucc a ∈ C
  · exact Or.inl ⟨cSucc a, Finset.mem_inter.mpr ⟨haB, haC⟩, hyu⟩
  · by_cases hbB : cPred b ∈ B
    · exact Or.inl ⟨cPred b, Finset.mem_inter.mpr ⟨hbB, hbC⟩, hyw⟩
    · obtain ⟨c, hnext_ac⟩ := exists_next_isNextAtt (mem_AttSet.mpr ha_att) (by omega)
      obtain ⟨c', hnext_cb⟩ := exists_prev_isNextAtt (mem_AttSet.mpr hb_att) (by omega)
      have hfd_ac : fdist a c = 3 := fdist_three_of_sdiff_BC hmax hconn hdisj hshort hnext_ac haC
      have hfd_cb : fdist c' b = 3 := fdist_three_of_sdiff_CB hmax hconn hdisj hshort hnext_cb hbB
      have ha_ne_i0 : a ≠ i0 := by
        intro he; subst a
        have hc_eq : c = a1 := by
          have h1 : fdist i0 c ≤ fdist i0 a1 := hnext_ac.min hi0_next.att_b hi0_next.ne.symm
          have h2 : fdist i0 a1 ≤ fdist i0 c := hi0_next.min hnext_ac.att_b hnext_ac.ne.symm
          exact pos_injective i0 (by change fdist i0 c = fdist i0 a1; omega)
        subst c
        exact hseg0_no_off hfd_ac y hyC hyH hyu.symm
      have hb_ne_i0 : b ≠ i0 := by
        intro he; subst b
        have hc'_eq : c' = alast := by
          have hsum_c' : pos i0 c' + fdist c' i0 = L :=
            BJCompLemma6.fdist_add_fdist_eq hnext_cb.ne.symm
          have hsum_al : pos i0 alast + fdist alast i0 = L :=
            BJCompLemma6.fdist_add_fdist_eq hlast_next.ne.symm
          by_contra hne
          rcases lt_or_gt_of_ne (fun h => hne (pos_injective i0 h)) with hlt | hgt
          · have hm : fdist c' i0 ≤ fdist c' alast := hnext_cb.min hlast_next.att_a (Ne.symm hne)
            have hsub := fdist_eq_sub_of_pos_le i0 c' alast (le_of_lt hlt)
            have := pos_lt i0 alast; omega
          · have hm : fdist alast i0 ≤ fdist alast c' := hlast_next.min hnext_cb.att_a hne
            have hsub := fdist_eq_sub_of_pos_le i0 alast c' (le_of_lt hgt)
            have := pos_lt i0 c'; omega
        subst c'
        exact hsegLast_no_off hfd_cb y hyC hyH hyw.symm
      have ha_ne_c' : a ≠ c' := by
        intro he; subst a
        have hcb : c = b := by
          have h1 : fdist c' c ≤ fdist c' b := hnext_ac.min hb_att hnext_cb.ne.symm
          have h2 : fdist c' b ≤ fdist c' c := hnext_cb.min hnext_ac.att_b hnext_ac.ne.symm
          exact pos_injective c' (by change fdist c' c = fdist c' b; omega)
        subst c
        have hcw : cSucc (cSucc c') = cPred b := by
          apply pos_injective c'
          have hne2 : cSucc (cSucc c') ≠ c' := fun h => by
            have : cSucc c' = cPred c' := by rw [← cPred_cSucc (cSucc c'), h]
            have := congrArg (pos c') this
            rw [pos_cSucc_self hL c', BJCompLemma5.pos_cPred_self hL c'] at this; omega
          rw [pos_cSucc_of_ne (base := c') hne2, pos_cSucc_self hL c',
              pos_cPred_of_ne (base := c') hnext_ac.ne]
          change 1 + 1 = fdist c' b - 1; omega
        exact false_of_insert_adj_cSucc hmax hyC (u := cSucc c') hyu.symm (by rwa [hcw])
      have hne_uw : cSucc a ≠ cPred b := fun he => haC (he ▸ hbC)
      exact Or.inr ⟨a, b, c, c', hnext_ac, hnext_cb, hfd_ac, hfd_cb,
        Finset.mem_sdiff.mpr ⟨haB, haC⟩, Finset.mem_sdiff.mpr ⟨hbC, hbB⟩,
        ha_ne_i0, hb_ne_i0, ha_ne_c', hyu, hyw,
        ⟨arc_len2_of_off hne_uw hcyc hyC hyH hyu.symm hyw⟩⟩

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ∈ [2r + 2, 3r]`:**
Component-wide version of `cone_short_off_vertex_dichotomy` via Module #216
(Module #221). -/
theorem cone_short_off_walk_dichotomy {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x z : Fin L, IsNextAtt G cyc H x z → fdist x z ≤ 3)
    {i0 a1 alast : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hseg0_no_off : fdist i0 a1 = 3 → ∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cSucc i0)) y)
    (hsegLast_no_off : fdist alast i0 = 3 → ∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cPred i0)) y)
    {y1 y2 : V} (p : G.Walk y1 y2)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H) :
    (∃ t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L),
      G.Adj y1 (cyc t) ∧ G.Adj y2 (cyc t) ∧
      (∀ u ∈ USucc G cyc H, G.Adj y2 u → u = cyc t) ∧
      (∀ w ∈ WPred G cyc H, G.Adj y2 w → w = cyc t)) ∨
    (∃ a b c c' : Fin L,
      IsNextAtt G cyc H a c ∧ IsNextAtt G cyc H c' b ∧
      fdist a c = 3 ∧ fdist c' b = 3 ∧
      cSucc a ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L) ∧
      cPred b ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L) ∧
      a ≠ i0 ∧ b ≠ i0 ∧ a ≠ c' ∧
      G.Adj y1 (cyc (cSucc a)) ∧ G.Adj y1 (cyc (cPred b)) ∧
      G.Adj y2 (cyc (cSucc a)) ∧ G.Adj y2 (cyc (cPred b)) ∧
      (∀ u ∈ USucc G cyc H, G.Adj y2 u → u = cyc (cSucc a)) ∧
      (∀ w ∈ WPred G cyc H, G.Adj y2 w → w = cyc (cPred b)) ∧
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))) := by
  have hy1 := hoff y1 (Walk.start_mem_support p)
  have hy2 := hoff y2 (Walk.end_mem_support p)
  obtain ⟨u2, ⟨hu2U, hy2u⟩, huniqU2⟩ :=
    off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hy2.1 hy2.2
  obtain ⟨w2, ⟨hw2W, hy2w⟩, huniqW2⟩ :=
    off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha hy2.1 hy2.2
  rcases cone_short_off_vertex_dichotomy hmax hconn hdisj hHno hHne hr3 halpha hshort
    huniv hi0_next hlast_next hseg0_no_off hsegLast_no_off hy1.1 hy1.2 with
    ⟨t, ht, h1t⟩ | ⟨a, b, c, c', hac, hcb, hfac, hfcb, huB, hwC, hai, hbi, hac', h1u, h1w, harc⟩
  · obtain ⟨au, hau, hau_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ht).1
    obtain ⟨aw, haw, haw_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ht).2
    have htU : cyc t ∈ USucc G cyc H := mem_USucc.mpr ⟨au, mem_AttSet.mp hau, by rw [hau_eq]⟩
    have htW : cyc t ∈ WPred G cyc H := mem_WPred.mpr ⟨aw, mem_AttSet.mp haw, by rw [haw_eq]⟩
    have heu := walk_off_same_U_nbr hmax hconn hdisj hHno hHne halpha p hoff htU hu2U h1t hy2u
    have hew := walk_off_same_W_nbr hmax hconn hdisj hHno hHne halpha p hoff htW hw2W h1t hy2w
    exact Or.inl ⟨t, ht, h1t, heu.symm ▸ hy2u,
      fun u hu hyu => (huniqU2 u ⟨hu, hyu⟩).trans heu.symm,
      fun w hw hyw => (huniqW2 w ⟨hw, hyw⟩).trans hew.symm⟩
  · have huU : cyc (cSucc a) ∈ USucc G cyc H := mem_USucc.mpr ⟨a, hac.att_a, rfl⟩
    have hwW : cyc (cPred b) ∈ WPred G cyc H := mem_WPred.mpr ⟨b, hcb.att_b, rfl⟩
    have heu := walk_off_same_U_nbr hmax hconn hdisj hHno hHne halpha p hoff huU hu2U h1u hy2u
    have hew := walk_off_same_W_nbr hmax hconn hdisj hHno hHne halpha p hoff hwW hw2W h1w hy2w
    exact Or.inr ⟨a, b, c, c', hac, hcb, hfac, hfcb, huB, hwC, hai, hbi, hac', h1u, h1w,
      heu.symm ▸ hy2u, hew.symm ▸ hy2w,
      fun u hu hyu => (huniqU2 u ⟨hu, hyu⟩).trans heu.symm,
      fun w hw hyw => (huniqW2 w ⟨hw, hyw⟩).trans hew.symm,
      harc⟩

end ProofGen.Conjecture199.BJLemmaVConeShortOffComp
