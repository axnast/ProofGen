import ProofGen.Conjecture199.Conjecture199BJCompLemma13MultiR3
import ProofGen.Conjecture199.Conjecture199BJCompR3Len8Closed
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL9ClosedMulti

/-!
# WOWII Conjecture 199 — **UNCONDITIONAL** Zero-`hsingle` Closure of `Cone G`, `r = 3` Short Slice (`L = 6, 7, 8, 9`) (Module #230)

Upgrades **Module #122** (`cone_r3_short_impossible`) to **arbitrary off-cycle
components of `G - (C ∪ H)`** (**ZERO `hsingle` assumption!**) by combining:
- **Module #171** (`lemma13_r3_len8_or_len9_multi`: eliminates `L = 6, 7`),
- **Module #190** (`r3_len8_false_multi`: eliminates `L = 8` unconditionally),
- **Module #193** (`cone_r3_L9_impossible_multi`: eliminates `L = 9` unconditionally)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeR3ShortMulti

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompAttach
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma13MultiR3
open ProofGen.Conjecture199.BJCompR3Len8Closed
open ProofGen.Conjecture199.BJLemmaVConeL9ClosedMulti
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **UNCONDITIONAL, ZERO-`hsingle` closure of `Cone G`, `r = 3` short-segment slice (Module #230):**
Eliminates ALL of `L = 6, 7, 8, 9` for arbitrary off-cycle components of `G - (C ∪ H)`. -/
theorem cone_r3_short_impossible_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (htough : NotInK G)
    {i0 : Fin L}
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv0 : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc i0) h)
    (hdeg2 : ∀ i : Fin L, i ≠ i0 →
      ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc i0 ∧ G.Adj (cyc i) y)
    (hconn_m : ∀ i : Fin L, i ≠ i0 →
      (G.induce (({cyc i0, cyc i} : Finset V) : Set V)ᶜ).Connected) :
    False := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  rcases lemma13_r3_len8_or_len9_multi hmax hconn hdisj hHno hHne hr hshort htough with
    ⟨hL8, hI1⟩ | ⟨hL9, _, hall3⟩
  · -- Case `L = 8`: extract the unique `s ∈ B ∩ C`, set `b2 = cPred s`, `a1 = cSucc s`,
    -- and get `b1` via `exists_next_isNextAtt a1` — then apply `r3_len8_false_multi` (#190)!
    let A := AttSet G cyc H
    let B := A.image (@cSucc L)
    let C := A.image (@cPred L)
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hI1
    have hs_mem : s ∈ B ∩ C := hs ▸ Finset.mem_singleton_self s
    obtain ⟨b2, hb2A, hb2_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs_mem).1
    obtain ⟨a1, ha1A, ha1_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs_mem).2
    have hsucc_b2 : cSucc b2 = s := hb2_eq
    have hpred_a1 : cPred a1 = s := ha1_eq
    have ha1_eq_succ : a1 = cSucc (cSucc b2) := by rw [hsucc_b2, ← hpred_a1, cSucc_cPred]
    have hfd_b2_a1 : fdist b2 a1 = 2 := by
      have hne1 : cSucc b2 ≠ b2 := fun h => by
        have := congrArg (pos b2) h; rw [pos_cSucc_self hL b2, pos_self] at this; omega
      have hne2 : cSucc (cSucc b2) ≠ b2 := fun h => by
        have : cSucc b2 = cPred b2 := by rw [← cPred_cSucc (cSucc b2), h]
        have := congrArg (pos b2) this
        rw [pos_cSucc_self hL b2, BJCompLemma5.pos_cPred_self hL b2] at this; omega
      change pos b2 a1 = 2
      rw [ha1_eq_succ, pos_cSucc_of_ne (base := b2) hne2, pos_cSucc_self hL b2]
    have hpos_b2 : pos a1 b2 = 6 := by
      have hsum := BJCompLemma6.fdist_add_fdist_eq (i := a1) (j := b2)
        (fun he => by rw [he, fdist_eq_zero_iff.mpr rfl] at hfd_b2_a1; omega)
      change pos a1 b2 + fdist b2 a1 = L at hsum; omega
    obtain ⟨b1, hnext_a1_b1⟩ := exists_next_isNextAtt ha1A (by omega)
    obtain ⟨b2', hnext_b1_b2⟩ := exists_next_isNextAtt (mem_AttSet.mpr hnext_a1_b1.att_b) (by omega)
    have hnot_I_b1 : ∀ x : Fin L, x ∈ A → x ≠ b2 → cSucc x ∉ C := fun x hx hne hm => by
      have hmem : cSucc x ∈ B ∩ C := Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hx, hm⟩
      rw [hs, Finset.mem_singleton] at hmem
      exact hne (cSucc_injective (hmem.trans hsucc_b2.symm))
    have hnot_I_a1 : ∀ x : Fin L, x ∈ A → x ≠ a1 → cPred x ∉ B := fun x hx hne hm => by
      have hmem : cPred x ∈ B ∩ C := Finset.mem_inter.mpr ⟨hm, Finset.mem_image_of_mem _ hx⟩
      rw [hs, Finset.mem_singleton] at hmem
      exact hne (cPred_injective' (hmem.trans hpred_a1.symm))
    have ha1_ne_b2 : a1 ≠ b2 := fun he => by
      rw [he, fdist_eq_zero_iff.mpr rfl] at hfd_b2_a1; omega
    have hfd_a1_b1 : fdist a1 b1 = 3 := by
      have hge2 := hnext_a1_b1.fdist_ge_two hmax hconn hdisj
      have hle3 := hshort a1 b1 hnext_a1_b1
      by_contra hne3
      have hf2 : fdist a1 b1 = 2 := by omega
      have heq : cSucc a1 = cPred b1 := pos_injective a1 (by
        rw [pos_cSucc_self hL a1, pos_cPred_of_ne (base := a1) hnext_a1_b1.ne]
        change 1 = fdist a1 b1 - 1; omega)
      exact hnot_I_b1 a1 ha1A ha1_ne_b2
        (heq ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext_a1_b1.att_b))
    have hp_b1 : pos a1 b1 = 3 := hfd_a1_b1
    have hb1_ne_b2 : b1 ≠ b2 := fun he => by rw [he] at hp_b1; omega
    have hb1_ne_a1 : b1 ≠ a1 := hnext_a1_b1.ne.symm
    have hhu1 := hnot_I_b1 a1 ha1A ha1_ne_b2
    have hhu2 := hnot_I_b1 b1 (mem_AttSet.mpr hnext_a1_b1.att_b) hb1_ne_b2
    have hhw1 := hnot_I_a1 b1 (mem_AttSet.mpr hnext_a1_b1.att_b) hb1_ne_a1
    have hhw2 := hnot_I_a1 b2 hb2A ha1_ne_b2.symm
    have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
      intro x hlt; apply pos_cSucc_of_ne; intro he
      have := congrArg (pos a1) (congrArg cPred he); rw [cPred_cSucc] at this
      have := BJCompLemma5.pos_cPred_self hL a1; omega
    have hu_ne : cSucc a1 ≠ cSucc b1 := fun he => by
      have := congrArg (pos a1) he
      rw [pos_cSucc_self hL a1, hsucc_lt b1 (by omega)] at this; omega
    have hw_ne : cPred b1 ≠ cPred b2 := fun he => by
      have := congrArg (pos a1) he
      have h1 := pos_cPred_of_ne (base := a1) (a := b1) hb1_ne_a1.symm
      have h2 := pos_cPred_of_ne (base := a1) (a := b2) ha1_ne_b2
      change pos a1 (cPred b1) = pos a1 b1 - 1 at h1
      change pos a1 (cPred b2) = pos a1 b2 - 1 at h2; omega
    exact r3_len8_false_multi hmax hconn hdisj hHno hG hκ hHne hr halpha hshort hL8 htough
      (mem_AttSet.mp ha1A) hnext_a1_b1.att_b (mem_AttSet.mp hb2A) hp_b1 hpos_b2
      (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ ha1A, hhu1⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext_a1_b1.att_b), hhu2⟩)
      hu_ne
      (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext_a1_b1.att_b), hhw1⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hb2A, hhw2⟩)
      hw_ne
  · -- Case `L = 9`: shift `i0` to `0 : Fin 9`, pin `AttSet = {0, 3, 6}`, and apply #193!
    subst hL9
    let cyc' : Fin 9 → V := fun j => cyc (i0 + j)
    have hshift_inj : Function.Injective (fun j : Fin 9 => i0 + j) := add_right_injective i0
    have hmax' : IsLongestCycle G 9 cyc' := by
      refine ⟨⟨by omega, hmax.1.2.1.comp hshift_inj, fun j => ?_⟩, hmax.2⟩
      change G.Adj (cyc (i0 + j)) (cyc (i0 + cSucc j))
      rw [show i0 + cSucc j = cSucc (i0 + j) from
        (by decide : ∀ u v : Fin 9, u + cSucc v = cSucc (u + v)) i0 j]
      exact hmax.1.2.2 (i0 + j)
    have hdisj' : ∀ x ∈ H, ∀ j : Fin 9, x ≠ cyc' j := fun x hx j => hdisj x hx (i0 + j)
    have hHno' : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ j : Fin 9, cyc' j = y := by
      intro x hx y hy hxy
      obtain ⟨k, hk⟩ := hHno x hx y hy hxy
      exact ⟨k - i0, by simpa [cyc'] using hk⟩
    have huniv0' : ∀ j : Fin 9, j ≠ 0 → G.Adj (cyc' 0) (cyc' j) := fun j hj => by
      have hne : i0 + j ≠ i0 := fun he => hj (by
        have := congrArg (· - i0) he; simpa using this)
      simpa [cyc'] using huniv0 (i0 + j) hne
    have hunivH' : ∀ h ∈ H, G.Adj (cyc' 0) h := fun h hh => by simpa [cyc'] using hunivH h hh
    have hAtt_eq_shift : ∀ j : Fin 9, j ∈ AttSet G cyc' H ↔ i0 + j ∈ AttSet G cyc H := fun j => by
      simp only [mem_AttSet, AttIdx, cyc']
    have hcard' : (AttSet G cyc' H).card = 3 := by
      have hbij : AttSet G cyc H = (AttSet G cyc' H).image (fun j => i0 + j) := by
        ext k; simp only [Finset.mem_image, hAtt_eq_shift]
        exact ⟨fun hk => ⟨k - i0, by simpa using hk, by abel⟩, fun ⟨j, hj, he⟩ => he ▸ hj⟩
      rw [hbij, Finset.card_image_of_injective _ hshift_inj] at hr; exact hr
    have h0A' : (0 : Fin 9) ∈ AttSet G cyc' H := (hAtt_eq_shift 0).mpr (by simpa using hi0A)
    obtain ⟨a, hnext_0a⟩ := exists_next_isNextAtt h0A' (by omega)
    obtain ⟨b, hnext_ab⟩ := exists_next_isNextAtt (mem_AttSet.mpr hnext_0a.att_b) (by omega)
    have hfd_shift : ∀ u v : Fin 9, fdist (i0 + u) (i0 + v) = fdist u v := by
      have hall : ∀ (k u v : Fin 9), fdist (k + u) (k + v) = fdist u v := by decide
      exact hall i0
    have hfd_0a : fdist (0 : Fin 9) a = 3 := by
      have hnx : IsNextAtt G cyc H i0 (i0 + a) := by
        refine ⟨mem_AttSet.mp hi0A, mem_AttSet.mp ((hAtt_eq_shift a).mp (mem_AttSet.mpr hnext_0a.att_b)),
          fun he => hnext_0a.ne (by simpa using congrArg (· - i0) he),
          fun w hw hwi => ?_⟩
        have hw' : AttIdx G cyc' H (w - i0) :=
          mem_AttSet.mp ((hAtt_eq_shift (w - i0)).mpr (by simpa using mem_AttSet.mpr hw))
        have hm : fdist 0 a ≤ fdist 0 (w - i0) := hnext_0a.min hw' (fun he => hwi (by
          have := congrArg (i0 + ·) he; simpa using this))
        have h1 : fdist i0 (i0 + a) = fdist (0 : Fin 9) a := by
          simpa using hfd_shift 0 a
        have h2 : fdist i0 w = fdist (0 : Fin 9) (w - i0) := by
          simpa [add_sub_cancel] using hfd_shift 0 (w - i0)
        omega
      have := hall3 i0 (i0 + a) hnx
      have h1 : fdist i0 (i0 + a) = fdist (0 : Fin 9) a := by simpa using hfd_shift 0 a
      omega
    have ha3 : a = 3 := by
      have : ∀ x : Fin 9, fdist (0 : Fin 9) x = 3 → x = 3 := by decide
      exact this a hfd_0a
    subst a
    have hfd_3b : fdist (3 : Fin 9) b = 3 := by
      have hnx : IsNextAtt G cyc H (i0 + 3) (i0 + b) := by
        refine ⟨mem_AttSet.mp ((hAtt_eq_shift 3).mp (mem_AttSet.mpr hnext_0a.att_b)),
          mem_AttSet.mp ((hAtt_eq_shift b).mp (mem_AttSet.mpr hnext_ab.att_b)),
          fun he => hnext_ab.ne (by simpa using congrArg (· - i0) he),
          fun w hw hwi => ?_⟩
        have hw' : AttIdx G cyc' H (w - i0) :=
          mem_AttSet.mp ((hAtt_eq_shift (w - i0)).mpr (by simpa using mem_AttSet.mpr hw))
        have hm : fdist 3 b ≤ fdist 3 (w - i0) := hnext_ab.min hw' (fun he => hwi (by
          have := congrArg (i0 + ·) he; simpa using this))
        have h1 : fdist (i0 + 3) (i0 + b) = fdist (3 : Fin 9) b := hfd_shift 3 b
        have h2 : fdist (i0 + 3) w = fdist (3 : Fin 9) (w - i0) := by
          simpa [add_sub_cancel] using hfd_shift 3 (w - i0)
        omega
      have := hall3 (i0 + 3) (i0 + b) hnx
      have h1 : fdist (i0 + 3) (i0 + b) = fdist (3 : Fin 9) b := hfd_shift 3 b
      omega
    have hb6 : b = 6 := by
      have : ∀ x : Fin 9, fdist (3 : Fin 9) x = 3 → x = 6 := by decide
      exact this b hfd_3b
    subst b
    have hA_eq : AttSet G cyc' H = ({0, 3, 6} : Finset (Fin 9)) := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h0A'
        · exact mem_AttSet.mpr hnext_0a.att_b
        · exact mem_AttSet.mpr hnext_ab.att_b
      · rw [hcard']; decide
    have hne_shift : ∀ j : Fin 9, j ≠ 0 → i0 + j ≠ i0 := fun j hj he =>
      hj (by have := congrArg (· - i0) he; simpa using this)
    have hc0 : cyc' 0 = cyc i0 := by simp [cyc']
    exact cone_r3_L9_impossible_multi hmax' hconn hdisj' hHno' hHne huniv0' hunivH' hA_eq
      (by rw [hcard']; rw [hr] at halpha; exact halpha) htough
      (by simpa [cyc'] using hdeg2 (i0 + 1) (hne_shift 1 (by decide)))
      (by simpa [cyc'] using hdeg2 (i0 + 8) (hne_shift 8 (by decide)))
      (by rw [hc0]; exact hconn_m (i0 + 3) (hne_shift 3 (by decide)))
      (by rw [hc0]; exact hconn_m (i0 + 6) (hne_shift 6 (by decide)))

end ProofGen.Conjecture199.BJLemmaVConeR3ShortMulti
