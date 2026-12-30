import ProofGen.Conjecture199.Conjecture199BJCompArcCompUW
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortIsoMirror

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 3r`: Off-Cycle Cross-Arc Extraction (Module #217)

Combines **Module #200** (`off_cycle_has_unique_U_nbr`, `off_cycle_has_unique_W_nbr`),
**Module #203** (`cone_short_seg0_u0_no_off_nbr`), **Module #204**
(`cone_short_segLast_wlast_no_off_nbr`), and `false_of_insert_adj_cSucc` (#186):

In `Cone G`, `L = 3r` (ALL segments have length 2: `∀ a b, IsNextAtt a b → fdist a b = 3`),
**ALL `r ≥ 3`**, **ZERO `hsingle`**:

1. **`cone_all_len2_off_forces_cross_arc`**:
   **Every** off-cycle vertex `y ∉ C ∪ H` gives a length-2 cross-arc
   `u_a — y — w_b` (`Arc G cyc H (cyc (cSucc a)) (cyc (cPred b))`) joining
   **two distinct segments** (`a ≠ b`, `cSucc a ≠ cSucc i0`, `cPred b ≠ cPred i0`)
   — i.e. strictly avoiding `i0`, `u0 = cSucc i0`, and `w_last = cPred i0`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeAllLen2Off

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompArcIndep
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompAttach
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

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 3r`:**
Every off-cycle vertex `y ∉ C ∪ H` yields a length-2 cross-arc `u_a — y — w_b`
joining **two distinct segments** and avoiding both `u0 = cSucc i0` and
`w_last = cPred i0` (Module #217). -/
theorem cone_all_len2_off_forces_cross_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {i0 a1 alast : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hall3 : ∀ a c : Fin L, IsNextAtt G cyc H a c → fdist a c = 3)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    ∃ a b c c' : Fin L,
      IsNextAtt G cyc H a c ∧ IsNextAtt G cyc H c' b ∧
      a ≠ i0 ∧ b ≠ i0 ∧ a ≠ c' ∧
      G.Adj y (cyc (cSucc a)) ∧ G.Adj y (cyc (cPred b)) ∧
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc (cPred b))) := by
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hshort : ∀ x z : Fin L, IsNextAtt G cyc H x z → fdist x z ≤ 3 :=
    fun x z hxz => le_of_eq (hall3 x z hxz)
  -- Get unique `U`-neighbor `cyc (cSucc a)` and unique `W`-neighbor `cyc (cPred b)`
  obtain ⟨u, ⟨huU, hyu⟩, _⟩ := off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hyC hyH
  obtain ⟨a, ha_att, rfl⟩ := mem_USucc.mp huU
  obtain ⟨w, ⟨hwW, hyw⟩, _⟩ := off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha hyC hyH
  obtain ⟨b, hb_att, rfl⟩ := mem_WPred.mp hwW
  obtain ⟨c, hnext_ac⟩ := exists_next_isNextAtt (mem_AttSet.mpr ha_att) (by omega)
  obtain ⟨c', hnext_cb⟩ := exists_prev_isNextAtt (mem_AttSet.mpr hb_att) (by omega)
  have ha_ne_i0 : a ≠ i0 := fun he => by
    subst a
    exact cone_short_seg0_u0_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
      huniv hi0_next (hall3 i0 a1 hi0_next) hyC hyH hyu.symm
  have hb_ne_i0 : b ≠ i0 := fun he => by
    subst b
    exact cone_short_segLast_wlast_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
      huniv hlast_next (hall3 alast i0 hlast_next) hyC hyH hyw.symm
  have hfd_ac : fdist a c = 3 := hall3 a c hnext_ac
  have hfd_cb : fdist c' b = 3 := hall3 c' b hnext_cb
  have ha_ne_c' : a ≠ c' := by
    intro he; subst he
    have hcb : c = b := by
      have h1 : fdist a c ≤ fdist a b := hnext_ac.min hb_att hnext_cb.ne.symm
      have h2 : fdist a b ≤ fdist a c := hnext_cb.min hnext_ac.att_b hnext_ac.ne.symm
      exact pos_injective a (by change fdist a c = fdist a b; omega)
    subst c
    have hcw : cSucc (cSucc a) = cPred b := by
      apply pos_injective a
      have hne1 : cSucc a ≠ a := fun h => by
        have := congrArg (pos a) h; rw [pos_cSucc_self hL a, pos_self] at this; omega
      have hne2 : cSucc (cSucc a) ≠ a := fun h => by
        have : cSucc a = cPred a := by rw [← cPred_cSucc (cSucc a), h]
        have := congrArg (pos a) this
        rw [pos_cSucc_self hL a, BJCompLemma5.pos_cPred_self hL a] at this; omega
      rw [pos_cSucc_of_ne (base := a) hne2,
          pos_cSucc_self hL a, pos_cPred_of_ne (base := a) hnext_ac.ne]
      change 1 + 1 = fdist a b - 1; omega
    exact false_of_insert_adj_cSucc hmax hyC (u := cSucc a) hyu.symm (by rwa [hcw])
  have hne_uw : cSucc a ≠ cPred b := by
    intro he
    have hcc : cPred b = cSucc a := he.symm
    have hfd_a_pb : fdist a (cPred b) = 1 := by rw [hcc]; exact pos_cSucc_self hL a
    have hfd_a_b : fdist a b = 2 := by
      have hne_ab : a ≠ b := fun h => by
        subst b
        change pos a (cPred a) = 1 at hfd_a_pb
        rw [BJCompLemma5.pos_cPred_self hL a] at hfd_a_pb
        have := hmax.1.1; omega
      have hp := pos_cPred_of_ne (base := a) hne_ab
      change fdist a (cPred b) = fdist a b - 1 at hp; omega
    have hge := hnext_ac.min hb_att (fun h => by
      subst h; rw [fdist_eq_zero_iff.mpr rfl] at hfd_a_b; omega)
    omega
  exact ⟨a, b, c, c', hnext_ac, hnext_cb, ha_ne_i0, hb_ne_i0, ha_ne_c', hyu, hyw,
    ⟨arc_len2_of_off hne_uw hcyc hyC hyH hyu.symm hyw⟩⟩

end ProofGen.Conjecture199.BJLemmaVConeAllLen2Off
