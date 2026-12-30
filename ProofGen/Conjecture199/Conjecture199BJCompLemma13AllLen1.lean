import ProofGen.Conjecture199.Conjecture199BJCompLemma13Exact
import ProofGen.Conjecture199.Conjecture199BJCompGlobal
import ProofGen.Conjecture199.Conjecture199BJCompLemma9V

/-!
# WOWII Conjecture 199 — Extremal `L = 2r` (All Length-1 Segments) Contradiction (Module #112)

Dual to `BJCompLemma13Exact` (Module #111), closes the lower extreme
`L = 2 * |AttSet|` of `2 * |AttSet| ≤ L ≤ 3 * |AttSet|` (Module #110):

1. **`all_len1_of_len_eq_two_mul`**: if `L = 2 * |AttSet|`, then **every**
   consecutive attachment pair satisfies `fdist a b = 2` (`|L_i| = 1`, `u_i = w_i`).
2. **`all_len1_cycle_partition`**: `univ = AttSet ∪ (AttSet.image cSucc)`
   (disjoint union), so every cycle vertex outside `Vatt` lies in `USucc`.
3. **`all_len1_not_notInK_of_single_comp`**: when every off-cycle vertex lies
   in `H` and `L = 2 * |AttSet|`, deleting `Vatt` (size `r`) leaves every vertex
   of `USucc` (size `r`) as an isolated singleton component plus `H`, giving
   `c(G - Vatt) ≥ r + 1 > |Vatt|` — **directly contradicting `NotInK G`!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13AllLen1

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `L = 2 * |AttSet|`, `AttSet` and `AttSet.image cSucc` partition `Fin L`. -/
lemma all_len1_cover {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hL2r : L = 2 * (AttSet G cyc H).card) :
    AttSet G cyc H ∪ (AttSet G cyc H).image (@cSucc L) = Finset.univ := by
  classical
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    obtain ⟨j, hjA, hEq⟩ := Finset.mem_image.mp hkB
    exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hjA)
      (hEq.symm ▸ mem_AttSet.mp hkA)
  apply Finset.eq_univ_of_card
  rw [Finset.card_union_of_disjoint hdisjAB, hBcard, Fintype.card_fin]
  change L = 2 * A.card at hL2r
  omega

/-- When `L = 2 * |AttSet|`, every consecutive attachment pair has `fdist a b = 2`. -/
theorem all_len1_of_len_eq_two_mul {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hL2r : L = 2 * (AttSet G cyc H).card)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b) :
    fdist a b = 2 := by
  have hge : 2 ≤ fdist a b := IsNextAtt.fdist_ge_two hmax hconn hdisj hnext
  by_contra hne
  have hgt : 3 ≤ fdist a b := by omega
  have hL : 3 ≤ L := hmax.1.1
  have hdlt : fdist a b < L := fdist_lt a b
  have h1 : fdist a (cSucc a) = 1 := pos_cSucc_self hL a
  have hne_a : cSucc (cSucc a) ≠ a := by
    intro h0
    have hpred : cSucc a = cPred a := by
      have := congrArg cPred h0
      simpa [cPred_cSucc] using this
    have hp : fdist a (cPred a) = L - 1 :=
      pos_eq_pred_of_cSucc_eq_base hL (cSucc_cPred a)
    rw [← hpred, h1] at hp
    omega
  have h2 : fdist a (cSucc (cSucc a)) = 2 := by
    have := pos_cSucc_of_ne (base := a) (a := cSucc a) hne_a
    change fdist a (cSucc (cSucc a)) = fdist a (cSucc a) + 1 at this
    omega
  have hcover := all_len1_cover hmax hconn hdisj hL2r
  have hmem : cSucc (cSucc a) ∈ AttSet G cyc H ∪ (AttSet G cyc H).image (@cSucc L) := by
    rw [hcover]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp hmem with hA | hB
  · exact hnext.not_att_of_onOpen ⟨by omega, by omega⟩ (mem_AttSet.mp hA)
  · obtain ⟨j, hjA, hEq⟩ := Finset.mem_image.mp hB
    have hja : j = cSucc a := cSucc_injective hEq
    rw [hja] at hjA
    exact false_of_att_consec hmax hconn hdisj hnext.att_a (mem_AttSet.mp hjA)

/-- **1-toughness contradiction for `L = 2 * |AttSet|` (single off-cycle component):**
If `L = 2 * |AttSet|`, `|AttSet| ≥ 1`, and every off-cycle vertex lies in `H`,
then `G - Vatt` has at least `|AttSet| + 1` connected components (every vertex of
`USucc` is isolated, plus `H`), contradicting `NotInK G`! -/
theorem all_len1_not_notInK_of_single_comp {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hL2r : L = 2 * (AttSet G cyc H).card)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G) : False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let Vset := Vatt G cyc H
  let Uset := USucc G cyc H
  have hVcard : Vset.card = (AttSet G cyc H).card := card_Vatt_eq_AttSet hcyc
  have hUcard : Uset.card = (AttSet G cyc H).card := card_USucc_eq_AttSet hcyc
  have hVne : Vset.Nonempty := by
    obtain ⟨a, ha⟩ := hAtt
    exact ⟨cyc a, mem_Vatt.mpr ⟨a, mem_AttSet.mp ha, rfl⟩⟩
  have hU_indep : G.IsIndepSet (Uset : Set V) := comp_U_indep hmax hconn hdisj
  have hcover := all_len1_cover hmax hconn hdisj hL2r
  have hU_disj_V : ∀ u ∈ Uset, u ∉ Vset := by
    intro u huU huV
    obtain ⟨j, hj, rfl⟩ := mem_USucc.mp huU
    obtain ⟨k, hk, hEq⟩ := mem_Vatt.mp huV
    have hkj : k = cSucc j := hcyc hEq
    exact false_of_att_consec hmax hconn hdisj hj (hkj ▸ hk)
  have hU_iso : ∀ u ∈ Uset, ∀ y : V, G.Adj u y → y ∈ Vset := by
    intro u huU y huy
    by_cases hyH : y ∈ H
    · obtain ⟨j, hj, rfl⟩ := mem_USucc.mp huU
      exact absurd (false_of_att_consec hmax hconn hdisj hj ⟨y, hyH, huy⟩) id
    · obtain ⟨t, rfl⟩ := hsingle y hyH
      have hmem : t ∈ AttSet G cyc H ∪ (AttSet G cyc H).image (@cSucc L) := by
        rw [hcover]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with hA | hB
      · exact mem_Vatt.mpr ⟨t, mem_AttSet.mp hA, rfl⟩
      · obtain ⟨k, hk, hEq⟩ := Finset.mem_image.mp hB
        have hyU : cyc t ∈ Uset := mem_USucc.mpr ⟨k, mem_AttSet.mp hk, congrArg cyc hEq⟩
        exact (hU_indep huU hyU (G.ne_of_adj huy) huy).elim
  obtain ⟨h0, hh0⟩ := hHne
  have hh0_notV : h0 ∉ Vset := not_mem_Vatt_of_mem_H hdisj hh0
  have hh0_notU : h0 ∉ Uset := by
    intro hm
    obtain ⟨j, _, hj⟩ := mem_USucc.mp hm
    exact hdisj h0 hh0 (cSucc j) hj.symm
  let f : {x : V // x ∈ insert h0 Uset} →
      (G.induce ((Vset : Set V)ᶜ)).ConnectedComponent :=
    fun ⟨x, hx⟩ => (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk ⟨x, by
      rcases Finset.mem_insert.mp hx with rfl | hxU
      · exact hh0_notV
      · exact hU_disj_V x hxU⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    change (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ =
      (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ at hxy
    rw [SimpleGraph.ConnectedComponent.eq] at hxy
    obtain ⟨w⟩ := hxy
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · rcases Finset.mem_insert.mp hy with rfl | hyU
      · rfl
      · cases w.reverse with
        | nil => exact absurd hyU hh0_notU
        | @cons _ z _ hadj _ =>
          exact absurd (hU_iso y hyU z.val hadj) z.property
    · rcases Finset.mem_insert.mp hy with rfl | hyU
      · cases w with
        | nil => exact absurd hxU hh0_notU
        | @cons _ z _ hadj _ =>
          exact absurd (hU_iso x hxU z.val hadj) z.property
      · cases w with
        | nil => rfl
        | @cons _ z _ hadj _ =>
          exact absurd (hU_iso x hxU z.val hadj) z.property
  have hle_comp := Nat.card_le_card_of_injective f hf_inj
  have hdom_card : Nat.card {x : V // x ∈ insert h0 Uset} = (insert h0 Uset).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hdom_card, Finset.card_insert_of_notMem hh0_notU, hUcard] at hle_comp
  have ht := htough Vset hVne
  omega

end ProofGen.Conjecture199.BJCompLemma13AllLen1
