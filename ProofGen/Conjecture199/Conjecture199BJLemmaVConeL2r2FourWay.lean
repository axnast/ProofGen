import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2AllRClose
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2CaseSplit

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: Eliminating Shared-`i0` (Exact 3-Way Reduction) (Module #229)

Combines **Module #197** (`cone_L2r2_shared_i0_all_r_false_of_kappa`) and
**Module #228** (`cone_L2r2_both_len1_at_i0_forces_r_ge_4`) to partition **ALL**
`L = 2r + 2` short-segment configurations in `Cone G` (**ALL `r ≥ 3`**,
**ALL `κ ≥ 3`**, **ZERO `hsingle` assumption**):

- **`cone_L2r2_elim_shared_i0_three_way`**:
  Shared universal `i0` (`fdist alast i0 = 3 ∧ fdist i0 a1 = 3`) is **impossible**
  (choosing `p := a1` with `pos alast a1 = 6` and `6 + 2 ≤ 2r + 2 = L` in #197!).
  Therefore, **one of exactly 3 surviving cases holds**:
  1. **`seg0` only**: `fdist alast i0 = 2 ∧ fdist i0 a1 = 3` (covered by #212, #218, #226),
  2. **`segLast` only**: `fdist alast i0 = 3 ∧ fdist i0 a1 = 2` (covered by #213, #219, #227),
  3. **Neither (Case 4)**: `fdist alast i0 = 2 ∧ fdist i0 a1 = 2 ∧ 4 ≤ r ∧ 10 ≤ L`
     (covered by #228; impossible for `r = 3`!).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2FourWay

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJLemmaVConeL2r2AllRClose
open ProofGen.Conjecture199.BJLemmaVConeL2r2CaseSplit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `κ ≥ 3`, `L = 2r + 2`:**
Eliminates shared universal `i0` outright via **Module #197** (`p := a1`), leaving
only the 3 surviving cases (`seg0` only, `segLast` only, or Case 4 with `r ≥ 4, L ≥ 10`)
(Module #229). -/
theorem cone_L2r2_elim_shared_i0_three_way {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hG : G.Connected)
    (hκ : 3 ≤ vertexConnectivity G)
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
    {i0 a1 alast : Fin L}
    (huniv : ∀ j : Fin L, j ≠ i0 → G.Adj (cyc i0) (cyc j))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0) :
    (fdist alast i0 = 2 ∧ fdist i0 a1 = 3) ∨
    (fdist alast i0 = 3 ∧ fdist i0 a1 = 2) ∨
    (fdist alast i0 = 2 ∧ fdist i0 a1 = 2 ∧ 4 ≤ (AttSet G cyc H).card ∧ 10 ≤ L) := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hL8 : 8 ≤ L := by omega
  have hge_l : 2 ≤ fdist alast i0 := hlast_next.fdist_ge_two hmax hconn hdisj
  have hle_l : fdist alast i0 ≤ 3 := hshort alast i0 hlast_next
  have hge_r : 2 ≤ fdist i0 a1 := hi0_next.fdist_ge_two hmax hconn hdisj
  have hle_r : fdist i0 a1 ≤ 3 := hshort i0 a1 hi0_next
  by_cases hl3 : fdist alast i0 = 3
  · by_cases hr3_r : fdist i0 a1 = 3
    · exfalso
      let B := (AttSet G cyc H).image (@cSucc L)
      let C := (AttSet G cyc H).image (@cPred L)
      have hp_i0 : pos alast i0 = 3 := hl3
      have hp_a1 : pos alast a1 = 6 := by
        have hiter : (ProofGen.Conjecture199.next^[6]) alast = a1 := by
          rw [show (6 : ℕ) = 3 + 3 by rfl, Function.iterate_add_apply]
          have h1 : (ProofGen.Conjecture199.next^[3]) alast = i0 := by
            have := next_iter_fdist alast i0; rwa [hl3] at this
          have h2 : (ProofGen.Conjecture199.next^[3]) i0 = a1 := by
            have := next_iter_fdist i0 a1; rwa [hr3_r] at this
          rw [h1, h2]
        exact ((next_iter_eq_iff (i := alast) (by omega) (pos_lt alast a1)).mp
          (hiter.trans (next_iter_fdist alast a1).symm)).symm
      have hsucc_lt : ∀ x : Fin L, pos alast x + 1 < L → pos alast (cSucc x) = pos alast x + 1 := by
        intro x hlt; apply pos_cSucc_of_ne; intro he
        have := congrArg (pos alast) (congrArg cPred he); rw [cPred_cSucc] at this
        have := BJCompLemma5.pos_cPred_self hL alast; omega
      have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
      have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
      change L + (B ∩ C).card = 3 * (AttSet G cyc H).card at hid
      have hno_att_between : ∀ x : Fin L, (pos alast x = 1 ∨ pos alast x = 2 ∨
          pos alast x = 4 ∨ pos alast x = 5) → ¬ AttIdx G cyc H x := by
        intro x hx hxa
        rcases hx with h1 | h2 | h4 | h5
        · have hne : x ≠ alast := fun he => by rw [he, pos_self] at h1; omega
          have hm := hlast_next.min hxa hne
          change pos alast i0 ≤ pos alast x at hm; omega
        · have hne : x ≠ alast := fun he => by rw [he, pos_self] at h2; omega
          have hm := hlast_next.min hxa hne
          change pos alast i0 ≤ pos alast x at hm; omega
        · have hne : x ≠ i0 := fun he => by rw [he] at h4; omega
          have hm := hi0_next.min hxa hne
          have hsub := fdist_eq_sub_of_pos_le alast i0 x (by omega)
          omega
        · have hne : x ≠ i0 := fun he => by rw [he] at h5; omega
          have hm := hi0_next.min hxa hne
          have hsub := fdist_eq_sub_of_pos_le alast i0 x (by omega)
          omega
      have hu1_notC : cSucc alast ∉ C := fun hm => by
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
        have hxpos : pos alast x = 2 := by
          have hp := congrArg (pos alast) he
          rw [pos_cSucc_self hL alast] at hp
          have hne : alast ≠ x := fun h => by
            subst x; rw [BJCompLemma5.pos_cPred_self hL alast] at hp; omega
          have hcp := pos_cPred_of_ne (base := alast) (a := x) hne
          change pos alast (cPred x) = pos alast x - 1 at hcp; omega
        exact hno_att_between x (Or.inr (Or.inl hxpos)) (mem_AttSet.mp hx)
      have hu2_notC : cSucc i0 ∉ C := fun hm => by
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
        have hxpos : pos alast x = 5 := by
          have hp := congrArg (pos alast) he
          rw [hsucc_lt i0 (by omega)] at hp
          have hne : alast ≠ x := fun h => by
            subst x; rw [BJCompLemma5.pos_cPred_self hL alast] at hp; omega
          have hcp := pos_cPred_of_ne (base := alast) (a := x) hne
          change pos alast (cPred x) = pos alast x - 1 at hcp; omega
        exact hno_att_between x (Or.inr (Or.inr (Or.inr hxpos))) (mem_AttSet.mp hx)
      have hw1_notB : cPred i0 ∉ B := fun hm => by
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
        have hxpos : pos alast x = 1 := by
          have hp := congrArg (pos alast) he
          have hcp := pos_cPred_of_ne (base := alast) (a := i0) hlast_next.ne
          change pos alast (cPred i0) = pos alast i0 - 1 at hcp
          have hne_s : cSucc x ≠ alast := fun h => by
            rw [h, pos_self] at hp; omega
          have hcs := pos_cSucc_of_ne (base := alast) (a := x) hne_s
          change pos alast (cSucc x) = pos alast x + 1 at hcs; omega
        exact hno_att_between x (Or.inl hxpos) (mem_AttSet.mp hx)
      have hw2_notB : cPred a1 ∉ B := fun hm => by
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
        have hxpos : pos alast x = 4 := by
          have hp := congrArg (pos alast) he
          have ha1_ne : alast ≠ a1 := fun h => by rw [← h, pos_self] at hp_a1; omega
          have hcp := pos_cPred_of_ne (base := alast) (a := a1) ha1_ne
          change pos alast (cPred a1) = pos alast a1 - 1 at hcp
          have hne_s : cSucc x ≠ alast := fun h => by
            rw [h, pos_self] at hp; omega
          have hcs := pos_cSucc_of_ne (base := alast) (a := x) hne_s
          change pos alast (cSucc x) = pos alast x + 1 at hcs; omega
        exact hno_att_between x (Or.inr (Or.inr (Or.inl hxpos))) (mem_AttSet.mp hx)
      have hu_ne : cSucc alast ≠ cSucc i0 := fun he => by
        have := congrArg (pos alast) he
        rw [pos_cSucc_self hL alast, hsucc_lt i0 (by omega)] at this; omega
      have hw_ne : cPred i0 ≠ cPred a1 := fun he => by
        have := congrArg (pos alast) he
        have ha1_ne : alast ≠ a1 := fun h => by rw [← h, pos_self] at hp_a1; omega
        have h1 := pos_cPred_of_ne (base := alast) (a := i0) hlast_next.ne
        have h2 := pos_cPred_of_ne (base := alast) (a := a1) ha1_ne
        change pos alast (cPred i0) = pos alast i0 - 1 at h1
        change pos alast (cPred a1) = pos alast a1 - 1 at h2; omega
      have hdeg : ∃ y1 y2 : V, y1 ≠ y2 ∧ y1 ≠ cyc i0 ∧ y2 ≠ cyc i0 ∧
          G.Adj (cyc (cPred i0)) y1 ∧ G.Adj (cyc (cPred i0)) y2 := by
        have hsep : ∀ S : Finset V, S.card < 3 → (G.induce ((S : Set V)ᶜ)).Connected :=
          fun S hS => by
            by_contra hnc
            have hle : vertexConnectivity G ≤ S.card := by
              by_contra hgt; push Not at hgt
              exact hnc (sepGe_of_vertexConnectivity hG rfl S (by omega))
            omega
        have hcyc : Function.Injective cyc := hmax.1.2.1
        have hw1_ne_i0 : cyc (cPred i0) ≠ cyc i0 := fun h => by
          have := congrArg (pos alast) (hcyc h)
          have hpw := pos_cPred_of_ne (base := alast) (a := i0) hlast_next.ne
          change pos alast (cPred i0) = pos alast i0 - 1 at hpw; omega
        obtain ⟨h0, hh0⟩ := hHne
        have hcard4 : 4 ≤ Fintype.card V := by
          have hle : L ≤ Fintype.card V := by
            simpa [Fintype.card_fin] using Fintype.card_le_of_injective cyc hcyc
          omega
        have hc1 := hsep {cyc i0} (by simp)
        obtain ⟨p1⟩ := hc1.preconnected ⟨cyc (cPred i0), by simp [hw1_ne_i0]⟩
          ⟨h0, by simp [hdisj h0 hh0 i0]⟩
        obtain ⟨y1, hy1z, hvy1⟩ : ∃ y1 : V, y1 ≠ cyc i0 ∧ G.Adj (cyc (cPred i0)) y1 := by
          cases p1 with
          | nil => exact absurd rfl (hdisj _ hh0 (cPred i0))
          | @cons _ w _ hadj _ => exact ⟨w.val, by simpa using w.property, hadj⟩
        have hc2 := hsep {cyc i0, y1} (by rw [Finset.card_pair hy1z.symm]; omega)
        obtain ⟨x2, hx2⟩ : ∃ x2 : V, x2 ∉ ({cyc (cPred i0), cyc i0, y1} : Finset V) := by
          by_contra hall; push Not at hall
          have hle := Finset.card_le_card (fun w _ => hall w : Finset.univ ⊆ _)
          have hle3 : ({cyc (cPred i0), cyc i0, y1} : Finset V).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (by
              have := Finset.card_insert_le (cyc i0) {y1}; simp at this; omega)
          rw [Finset.card_univ] at hle; omega
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx2
        obtain ⟨p2⟩ := hc2.preconnected ⟨cyc (cPred i0), by simp [hw1_ne_i0, G.ne_of_adj hvy1]⟩
          ⟨x2, by simp [hx2.2.1, hx2.2.2]⟩
        cases p2 with
        | nil => exact absurd rfl hx2.1
        | @cons _ w _ hadj _ =>
          have hw := w.property
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hw
          exact ⟨y1, w.val, Ne.symm hw.2, hy1z, hw.1, hvy1, hadj⟩
      exact cone_L2r2_shared_i0_all_r_false_multi hmax hconn hdisj hHno hHne
        hr3 halpha hshort hL2r2 htough huniv
        hlast_next.att_a hlast_next.att_b hi0_next.att_b hi0_next.att_b
        hp_i0 hp_a1 (by omega) (by omega)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hlast_next.att_a), hu1_notC⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hlast_next.att_b), hu2_notC⟩)
        hu_ne
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hlast_next.att_b), hw1_notB⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hi0_next.att_b), hw2_notB⟩)
        hw_ne hdeg
    · exact Or.inr (Or.inl ⟨hl3, by omega⟩)
  · by_cases hr3_r : fdist i0 a1 = 3
    · exact Or.inl ⟨by omega, hr3_r⟩
    · have hfl2 : fdist alast i0 = 2 := by omega
      have hfr2 : fdist i0 a1 = 2 := by omega
      obtain ⟨hr4, hL10, _⟩ := cone_L2r2_both_len1_at_i0_forces_r_ge_4 hmax hconn hdisj
        hr3 hshort hL2r2 hi0_next hlast_next hfr2 hfl2
      exact Or.inr (Or.inr ⟨hfl2, hfr2, hr4, hL10⟩)

end ProofGen.Conjecture199.BJLemmaVConeL2r2FourWay
