import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Core
import ProofGen.Conjecture199.Conjecture199BJCompGlobal
import ProofGen.Conjecture199.Conjecture199BJCompLemma5

/-!
# WOWII Conjecture 199 — A.1: `tree(G) ≤ 4` Forced Cycle-Attachment Chords (Module #261)

In ANY graph `G` with `TreeLe G 4`, longest cycle `cyc : Fin L → V`, connected
component `H` disjoint from `C`, and ANY two distinct attachments `a ≠ b` in
`AttSet G cyc H` sharing a common neighbor `h ∈ H` (`h ~ cyc a`, `h ~ cyc b`):

- **`u_a — a — h — b — u_b`** is an induced `P₅` (since `h ≁ u_a`, `h ≁ u_b`
  by `false_of_att_consec` and `u_a ≁ u_b` by `comp_U_indep`) **unless**
  `G.Adj (cyc a) (cyc b) ∨ G.Adj (cyc (cSucc a)) (cyc b) ∨ G.Adj (cyc a) (cyc (cSucc b))`!
- **`w_a — a — h — b — w_b`** is an induced `P₅` **unless**
  `G.Adj (cyc a) (cyc b) ∨ G.Adj (cyc (cPred a)) (cyc b) ∨ G.Adj (cyc a) (cyc (cPred b))`!

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4CycleP5

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Forced `USucc` chord under `TreeLe G 4` (Module #261):**
For any two distinct attachments `a ≠ b` sharing a neighbor `h ∈ H`,
at least one of `a ~ b`, `cSucc a ~ b`, or `a ~ cSucc b` holds. -/
theorem tree4_forced_succ_chord {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (htree : TreeLe G 4)
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} {h : V}
    (hab : a ≠ b)
    (ha : AttIdx G cyc H a) (hb : AttIdx G cyc H b)
    (hhH : h ∈ H) (hah : G.Adj (cyc a) h) (hbh : G.Adj (cyc b) h) :
    G.Adj (cyc a) (cyc b) ∨ G.Adj (cyc (cSucc a)) (cyc b) ∨ G.Adj (cyc a) (cyc (cSucc b)) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnab, hnuab, hnaub⟩ := hnot
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hno_h_ua : ¬ G.Adj (cyc (cSucc a)) h := fun hadj =>
    false_of_att_consec hmax hconn hdisj ha ⟨h, hhH, hadj⟩
  have hno_h_ub : ¬ G.Adj (cyc (cSucc b)) h := fun hadj =>
    false_of_att_consec hmax hconn hdisj hb ⟨h, hhH, hadj⟩
  have hno_ua_ub : ¬ G.Adj (cyc (cSucc a)) (cyc (cSucc b)) := fun hadj =>
    comp_U_indep hmax hconn hdisj
      (Finset.mem_coe.mpr (mem_USucc.mpr ⟨a, ha, rfl⟩))
      (Finset.mem_coe.mpr (mem_USucc.mpr ⟨b, hb, rfl⟩))
      (hcyc.ne (fun he => hab (cSucc_injective he))) hadj
  have ha_ua : G.Adj (cyc a) (cyc (cSucc a)) := hmax.1.2.2 a
  have hb_ub : G.Adj (cyc b) (cyc (cSucc b)) := hmax.1.2.2 b
  have hne_a_ua : a ≠ cSucc a := fun he => G.ne_of_adj ha_ua (congrArg cyc he)
  have hne_b_ub : b ≠ cSucc b := fun he => G.ne_of_adj hb_ub (congrArg cyc he)
  have hne_ua_b : cSucc a ≠ b := fun he =>
    false_of_att_consec hmax hconn hdisj ha (he ▸ hb)
  have hne_a_ub : a ≠ cSucc b := fun he =>
    false_of_att_consec hmax hconn hdisj hb (he.symm ▸ ha)
  have hnd : ([cyc (cSucc a), cyc a, h, cyc b, cyc (cSucc b)] : List V).Nodup := by
    simp [hcyc.ne hne_a_ua.symm, (hdisj h hhH (cSucc a)).symm,
          hcyc.ne hne_ua_b, hcyc.ne (fun he => hab (cSucc_injective he)),
          (hdisj h hhH a).symm, hcyc.ne hab, hcyc.ne hne_a_ub,
          hdisj h hhH b, hdisj h hhH (cSucc b), hcyc.ne hne_b_ub]
  exact no_induced_p5_of_tree_le_4 htree
    ha_ua.symm hah hbh.symm hb_ub
    hno_h_ua hnuab hno_ua_ub hnab hnaub (fun he => hno_h_ub he.symm) hnd

/-- **Forced `WPred` chord under `TreeLe G 4` (Module #261):**
For any two distinct attachments `a ≠ b` sharing a neighbor `h ∈ H`,
at least one of `a ~ b`, `cPred a ~ b`, or `a ~ cPred b` holds. -/
theorem tree4_forced_pred_chord {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (htree : TreeLe G 4)
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} {h : V}
    (hab : a ≠ b)
    (ha : AttIdx G cyc H a) (hb : AttIdx G cyc H b)
    (hhH : h ∈ H) (hah : G.Adj (cyc a) h) (hbh : G.Adj (cyc b) h) :
    G.Adj (cyc a) (cyc b) ∨ G.Adj (cyc (cPred a)) (cyc b) ∨ G.Adj (cyc a) (cyc (cPred b)) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnab, hnwab, hnawb⟩ := hnot
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hno_h_wa : ¬ G.Adj (cyc (cPred a)) h := fun hadj => by
    have hnext_a : AttIdx G cyc H (cSucc (cPred a)) := by simpa [cSucc_cPred] using ha
    exact false_of_att_consec hmax hconn hdisj ⟨h, hhH, hadj⟩ hnext_a
  have hno_h_wb : ¬ G.Adj (cyc (cPred b)) h := fun hadj => by
    have hnext_b : AttIdx G cyc H (cSucc (cPred b)) := by simpa [cSucc_cPred] using hb
    exact false_of_att_consec hmax hconn hdisj ⟨h, hhH, hadj⟩ hnext_b
  have hpred_inj : Function.Injective (@cPred L) := fun x y h => by
    rw [← cSucc_cPred x, ← cSucc_cPred y, h]
  have hno_wa_wb : ¬ G.Adj (cyc (cPred a)) (cyc (cPred b)) := fun hadj =>
    comp_W_indep hmax hconn hdisj
      (Finset.mem_coe.mpr (mem_WPred.mpr ⟨a, ha, rfl⟩))
      (Finset.mem_coe.mpr (mem_WPred.mpr ⟨b, hb, rfl⟩))
      (hcyc.ne (fun he => hab (hpred_inj he))) hadj
  have hwa_a : G.Adj (cyc (cPred a)) (cyc a) := by
    have := hmax.1.2.2 (cPred a); simpa [cSucc_cPred] using this
  have hwb_b : G.Adj (cyc (cPred b)) (cyc b) := by
    have := hmax.1.2.2 (cPred b); simpa [cSucc_cPred] using this
  have hne_wa_a : cPred a ≠ a := fun he => G.ne_of_adj hwa_a (congrArg cyc he)
  have hne_wb_b : cPred b ≠ b := fun he => G.ne_of_adj hwb_b (congrArg cyc he)
  have hne_wa_b : cPred a ≠ b := fun he => by
    have hnext_a : AttIdx G cyc H (cSucc (cPred a)) := by simpa [cSucc_cPred] using ha
    exact false_of_att_consec hmax hconn hdisj (he ▸ hb) hnext_a
  have hne_a_wb : a ≠ cPred b := fun he => by
    have hnext_b : AttIdx G cyc H (cSucc (cPred b)) := by simpa [cSucc_cPred] using hb
    exact false_of_att_consec hmax hconn hdisj (he.symm ▸ ha) hnext_b
  have hne_wa_wb : ¬ cyc (cPred a) = cyc (cPred b) := fun he => hab (hpred_inj (hcyc he))
  have hnd : ([cyc (cPred a), cyc a, h, cyc b, cyc (cPred b)] : List V).Nodup := by
    simp [hcyc.ne hne_wa_a, (hdisj h hhH (cPred a)).symm,
          hcyc.ne hne_wa_b, hne_wa_wb,
          (hdisj h hhH a).symm, hcyc.ne hab, hcyc.ne hne_a_wb,
          hdisj h hhH b, hdisj h hhH (cPred b), hcyc.ne hne_wb_b.symm]
  exact no_induced_p5_of_tree_le_4 htree
    hwa_a hah hbh.symm hwb_b.symm
    hno_h_wa hnwab hno_wa_wb hnab hnawb (fun he => hno_h_wb he.symm) hnd

end ProofGen.Conjecture199.Kappa2Tree4CycleP5
