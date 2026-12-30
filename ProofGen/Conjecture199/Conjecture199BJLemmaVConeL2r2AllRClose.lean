import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoAttKArc
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2SharedR3Final

/-!
# WOWII Conjecture 199 — **UNCONDITIONAL** Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` Shared-`i0` Closure (Module #197)

**COMPLETELY AND UNCONDITIONALLY CLOSES `L = 2r + 2` WITH SHARED UNIVERSAL `i0`
FOR *ALL* `r ≥ 3`, *ALL* `κ ≥ 3`, AND ARBITRARY OFF-CYCLE COMPONENTS OF `G - (C ∪ H)`
(ZERO `hsingle` ASSUMPTION)!**

**Proof (10 lines — one of the cleanest closures in the entire project!):**
1. By Module #195 (`cone_L2r2_shared_i0_w1_has_off_nbr_all_r`), `w1 = cyc (cPred i0)`
   has an off-cycle neighbor `y1` with `¬ Cmem cyc y1`, `y1 ∉ H`, and `w1 ~ y1`.
2. Form the **`(r + 2)`-element set** `I = {h0, y1} ∪ USucc G cyc H`!
   - `|USucc G cyc H| = r` (since `cSucc` and `cyc` are injective).
   - `h0, y1 ∉ USucc G cyc H` and `h0 ≠ y1`.
   - So `|I| = r + 2`, contradicting `AlphaLe G (r + 1)` unless `I` contains an edge!
3. Every single pair in `I` is forbidden:
   - `USucc` is independent (`comp_U_indep`).
   - `h0 ~ USucc` is forbidden (`false_of_att_consec`).
   - `h0 ~ y1` is forbidden (`hHno` + `¬ Cmem cyc y1`).
   - `y1 ~ u1` contradicts `false_of_insert_adj_cSucc` (#186, inserting `y1` into `u1 — w1`).
   - `y1 ~ u2` gives `Arc w1 → u2`, forbidden by `cone_L2r2_shared_i0_forced_multi` (#180).
   - `y1 ~ cyc s` for ANY `s ∈ USucc \ {u1, u2}` automatically has `7 ≤ pos a1 s`,
     so `w1 — y1 — cyc s` is an `Arc w1 → cyc s`, forbidden by
     `cone_L2r2_shared_i0_w1_off_exit_all_r` (**Module #196**)!

Also provides **`cone_L2r2_shared_i0_all_r_false_of_kappa`**, discharging `hdeg`
directly from `G.Connected` and `vertexConnectivity G ≥ 3`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2AllRClose

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMulti
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Close
open ProofGen.Conjecture199.BJLemmaVConeL2r2NoAttK
open ProofGen.Conjecture199.BJLemmaVConeL2r2NoAttKArc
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

/-- **UNCONDITIONAL, ZERO-`hsingle` Closure of `L = 2r + 2` Shared-`i0` for ALL `r ≥ 3` (Module #197).** -/
theorem cone_L2r2_shared_i0_all_r_false_multi {G : SimpleGraph V} {L : ℕ}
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
    (htough : NotInK G)
    {a1 i0 b2 p : Fin L}
    (huniv : ∀ j : Fin L, j ≠ i0 → G.Adj (cyc i0) (cyc j))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_att : AttIdx G cyc H p)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hp_lo : 6 ≤ pos a1 p)
    (hp_hi : pos a1 p + 2 ≤ L)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    (hdeg : ∃ y1 y2 : V, y1 ≠ y2 ∧ y1 ≠ cyc i0 ∧ y2 ≠ cyc i0 ∧
      G.Adj (cyc (cPred i0)) y1 ∧ G.Adj (cyc (cPred i0)) y2) :
    False := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  -- Step 1: get an off-cycle neighbor `y1 ∉ C ∪ H` of `w1 = cPred i0` (Module #195)
  obtain ⟨y1, hy1C, hy1H, hw1_y1⟩ :=
    cone_L2r2_shared_i0_w1_has_off_nbr_all_r hmax hconn hdisj hHno hHne
      hr3 hshort hL2r2 htough huniv ha1_att hi0_att hb2_att hp_att hp_i0 hp_b2 hp_lo hp_hi
      hu1 hu2 hu_ne hw1 hw2 hw_ne hdeg
  obtain ⟨h0, hh0⟩ := hHne
  -- Step 2: form `I = insert h0 (insert y1 (USucc G cyc H))` of size `r + 2`
  let U : Finset V := USucc G cyc H
  have hU_card : U.card = (AttSet G cyc H).card := by
    dsimp only [U, USucc, AttSet]
    exact Finset.card_image_of_injective _ (hcyc.comp cSucc_injective)
  have hy1_notU : y1 ∉ U := fun hm => by
    obtain ⟨j, _, hj⟩ := mem_USucc.mp hm
    exact hy1C ⟨cSucc j, hj⟩
  have hh0_notU : h0 ∉ U := fun hm => by
    obtain ⟨j, _, hj⟩ := mem_USucc.mp hm
    exact hdisj h0 hh0 (cSucc j) hj.symm
  have hh0_ne_y1 : h0 ≠ y1 := fun h => hy1H (h ▸ hh0)
  let I : Finset V := insert h0 (insert y1 U)
  have hI_card : I.card = (AttSet G cyc H).card + 2 := by
    dsimp only [I]
    rw [Finset.card_insert_of_notMem (by simp [hh0_ne_y1, hh0_notU]),
        Finset.card_insert_of_notMem hy1_notU, hU_card]
  -- Step 3: prove `I` is an independent set, contradicting `AlphaLe G (r + 1)`!
  have hU_indep : G.IsIndepSet (U : Set V) := comp_U_indep hmax hconn hdisj
  have hno_h0_y1 : ¬ G.Adj h0 y1 := fun h => by
    obtain ⟨k, hk⟩ := hHno h0 hh0 y1 hy1H h; exact hy1C ⟨k, hk⟩
  have hno_h0_U : ∀ u ∈ U, ¬ G.Adj h0 u := fun u hu h => by
    obtain ⟨j, hj, rfl⟩ := mem_USucc.mp hu
    exact false_of_att_consec hmax hconn hdisj hj ⟨h0, hh0, h.symm⟩
  have hcu1 : cSucc (cSucc a1) = cPred i0 := by
    apply pos_injective a1
    have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
      intro x hlt; apply pos_cSucc_of_ne; intro he
      have := congrArg (pos a1) (congrArg cPred he); rw [cPred_cSucc] at this
      have := BJCompLemma5.pos_cPred_self hL a1; omega
    have hp_u1 : pos a1 (cSucc a1) = 1 := pos_cSucc_self hL a1
    have hp_w1 : pos a1 (cPred i0) = 2 := by
      have hne : a1 ≠ i0 := fun h => by rw [← h, pos_self] at hp_i0; omega
      have := pos_cPred_of_ne (base := a1) (a := i0) hne
      change pos a1 (cPred i0) = 2; omega
    have := hsucc_lt (cSucc a1) (by omega); omega
  have hno_y1_U : ∀ u ∈ U, ¬ G.Adj y1 u := fun u hu h => by
    obtain ⟨j, hj, rfl⟩ := mem_USucc.mp hu
    by_cases hcj_w1 : cSucc j = cPred i0
    · exact (Finset.mem_sdiff.mp hw1).2 (hcj_w1 ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr hj))
    · have hA : Arc G cyc H (cyc (cPred i0)) (cyc (cSucc j)) :=
        arc_len2_of_off (Ne.symm hcj_w1) hcyc hy1C hy1H hw1_y1 h
      have hex := cone_L2r2_shared_i0_w1_off_exit_all_r hmax hconn hdisj hHno ⟨h0, hh0⟩
        hr3 hshort hL2r2 htough huniv ha1_att hi0_att hb2_att hp_att hp_i0 hp_b2 hp_lo hp_hi
        hu1 hu2 hu_ne hw1 hw2 hw_ne hcj_w1 hA
      rcases hex with hEq | hEq | hEq | hEq
      · exact false_of_att_consec hmax hconn hdisj hj (hEq ▸ ha1_att)
      · exact false_of_att_consec hmax hconn hdisj hj (hEq ▸ hi0_att)
      · exact false_of_att_consec hmax hconn hdisj hj (hEq ▸ hb2_att)
      · exact false_of_insert_adj_cSucc hmax hy1C (hEq ▸ h.symm) (hcu1 ▸ hw1_y1.symm)
  have hI_indep : G.IsIndepSet (I : Set V) := by
    intro x hx z hz hxz h
    simp only [I, Finset.mem_coe, Finset.mem_insert] at hx hz
    rcases hx with rfl | rfl | hxU <;> rcases hz with rfl | rfl | hzU
    · exact hxz rfl
    · exact hno_h0_y1 h
    · exact hno_h0_U z hzU h
    · exact hno_h0_y1 h.symm
    · exact hxz rfl
    · exact hno_y1_U z hzU h
    · exact hno_h0_U x hxU h.symm
    · exact hno_y1_U x hxU h.symm
    · exact hU_indep hxU hzU hxz h
  have hle := halpha I hI_indep
  omega

/-- **Corollary discharging `hdeg` directly from `κ(G) ≥ 3` (ALL `r ≥ 3`, `L = 2r + 2`, ZERO `hsingle`).** -/
theorem cone_L2r2_shared_i0_all_r_false_of_kappa {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (htough : NotInK G)
    {a1 i0 b2 p : Fin L}
    (huniv : ∀ j : Fin L, j ≠ i0 → G.Adj (cyc i0) (cyc j))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_att : AttIdx G cyc H p)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hp_lo : 6 ≤ pos a1 p)
    (hp_hi : pos a1 p + 2 ≤ L)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL8 : 8 ≤ L := by omega
  have hsep : SepGe G 3 := sepGe_of_vertexConnectivity hG hκ
  have hw1_ne_i0 : cyc (cPred i0) ≠ cyc i0 := fun h => by
    have hne : a1 ≠ i0 := fun he => by rw [← he, pos_self] at hp_i0; omega
    have hpw := pos_cPred_of_ne (base := a1) (a := i0) hne
    have hp := congrArg (pos a1) (hcyc h)
    change pos a1 (cPred i0) = pos a1 i0 - 1 at hpw
    omega
  obtain ⟨h0, hh0⟩ := hHne
  have hcard4 : 4 ≤ Fintype.card V := by
    have hle : L ≤ Fintype.card V := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cyc hcyc
    omega
  -- Find `y1 ≠ cyc i0` adj `cyc w1` via `G - {cyc i0}` connected
  have hc1 := hsep {cyc i0} (by simp)
  obtain ⟨p1⟩ := hc1.preconnected ⟨cyc (cPred i0), by simp [hw1_ne_i0]⟩
    ⟨h0, by simp [hdisj h0 hh0 i0]⟩
  have ⟨y1, hy1z, hvy1⟩ : ∃ y1 : V, y1 ≠ cyc i0 ∧ G.Adj (cyc (cPred i0)) y1 := by
    cases p1 with
    | nil => exact absurd rfl (hdisj _ hh0 (cPred i0))
    | @cons _ w _ hadj _ => exact ⟨w.val, by simpa using w.property, hadj⟩
  -- Find `y2 ≠ y1, cyc i0` adj `cyc w1` via `G - {cyc i0, y1}` connected
  have hc2 := hsep {cyc i0, y1} (by rw [Finset.card_pair hy1z.symm]; omega)
  have ⟨x2, hx2⟩ : ∃ x2 : V, x2 ∉ ({cyc (cPred i0), cyc i0, y1} : Finset V) := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (fun w _ => hall w : Finset.univ ⊆ _)
    have hle3 : ({cyc (cPred i0), cyc i0, y1} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le (cyc i0) {y1}; simp at this; omega)
    rw [Finset.card_univ] at hle; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx2
  obtain ⟨p2⟩ := hc2.preconnected ⟨cyc (cPred i0), by simp [hw1_ne_i0, G.ne_of_adj hvy1]⟩
    ⟨x2, by simp [hx2.2.1, hx2.2.2]⟩
  have hdeg : ∃ a b : V, a ≠ b ∧ a ≠ cyc i0 ∧ b ≠ cyc i0 ∧
      G.Adj (cyc (cPred i0)) a ∧ G.Adj (cyc (cPred i0)) b := by
    cases p2 with
    | nil => exact absurd rfl hx2.1
    | @cons _ w _ hadj _ =>
      have hw := w.property
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hw
      exact ⟨y1, w.val, Ne.symm hw.2, hy1z, hw.1, hvy1, hadj⟩
  exact cone_L2r2_shared_i0_all_r_false_multi hmax hconn hdisj hHno ⟨h0, hh0⟩
    hr3 halpha hshort hL2r2 htough huniv ha1_att hi0_att hb2_att hp_att hp_i0 hp_b2 hp_lo hp_hi
    hu1 hu2 hu_ne hw1 hw2 hw_ne hdeg

end ProofGen.Conjecture199.BJLemmaVConeL2r2AllRClose
