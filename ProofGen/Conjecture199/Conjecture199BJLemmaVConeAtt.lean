import ProofGen.Conjecture199.Conjecture199BJLemmaVFinal
import ProofGen.Conjecture199.Conjecture199BJCompLemma9V

/-!
# WOWII Conjecture 199 — Universal Attachment Facts for `Cone G` (Module #105)

Captures the exact structural consequences of the universal vertex `cyc i0 = none`
inside the non-Hamiltonian branch of `BJLemmaVFinal.lemmaV_traceable_or_four_way`
(Module #104):
1. `universal_idx_mem_AttSet`: `i0 ∈ AttSet (Cone G) cyc H` (and `none ∈ Vatt`);
2. `universal_not_mem_USucc`: `none ∉ USucc (Cone G) cyc H`;
3. `universal_not_mem_WPred`: `none ∉ WPred (Cone G) cyc H`;
4. `universal_adj_all_cycle_ne`: `∀ k ≠ i0, (Cone G).Adj (cyc i0) (cyc k)`;
5. `lemmaV_traceable_or_cone_att`: enriches `lemmaV_traceable_or_four_way` with all
   four universal-vertex attachment properties.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeAtt

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1Tight
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJPetersen
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJLemmaVFinal
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `cyc i0 = none`, `H` is nonempty, and `none ∉ H`, then `i0` is an
attachment index of `H` in `Cone G`. -/
lemma universal_attIdx {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    {i0 : Fin L} (hi0 : cyc i0 = none)
    (hHne : H.Nonempty) (hnone_notH : (none : Option V) ∉ H) :
    AttIdx (Cone G) cyc H i0 := by
  obtain ⟨h, hhH⟩ := hHne
  refine ⟨h, hhH, ?_⟩
  rw [hi0]
  cases h with
  | none => exact absurd hhH hnone_notH
  | some _ => trivial

/-- The universal vertex `cyc i0 = none` is adjacent to every other cycle vertex. -/
lemma universal_adj_all_cycle_ne {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V}
    (hinj : Function.Injective cyc)
    {i0 : Fin L} (hi0 : cyc i0 = none)
    {k : Fin L} (hk : k ≠ i0) :
    (Cone G).Adj (cyc i0) (cyc k) := by
  rw [hi0]
  have hne : cyc k ≠ none := fun h => hk (hinj (h.trans hi0.symm))
  cases h : cyc k with
  | none => exact absurd h hne
  | some _ => trivial

/-- The universal vertex `none` never lies in `USucc (Cone G) cyc H`. -/
lemma universal_not_mem_USucc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    (hconn : ((Cone G).induce (H : Set (Option V))).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 : Fin L} (hi0 : cyc i0 = none)
    (hHne : H.Nonempty) (hnone_notH : (none : Option V) ∉ H) :
    (none : Option V) ∉ USucc (Cone G) cyc H := by
  intro hm
  rw [mem_USucc] at hm
  obtain ⟨j, hj_att, hEq⟩ := hm
  have hcs : cSucc j = i0 := hmax.1.2.1 (hEq.trans hi0.symm)
  have hi0_att : AttIdx (Cone G) cyc H i0 := universal_attIdx hi0 hHne hnone_notH
  exact false_of_att_consec hmax hconn hdisj hj_att (hcs.symm ▸ hi0_att)

/-- The universal vertex `none` never lies in `WPred (Cone G) cyc H`. -/
lemma universal_not_mem_WPred {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    (hconn : ((Cone G).induce (H : Set (Option V))).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 : Fin L} (hi0 : cyc i0 = none)
    (hHne : H.Nonempty) (hnone_notH : (none : Option V) ∉ H) :
    (none : Option V) ∉ WPred (Cone G) cyc H := by
  intro hm
  rw [mem_WPred] at hm
  obtain ⟨j, hj_att, hEq⟩ := hm
  have hcp : cPred j = i0 := hmax.1.2.1 (hEq.trans hi0.symm)
  have hcs : cSucc i0 = j := by rw [← hcp, cSucc_cPred]
  have hi0_att : AttIdx (Cone G) cyc H i0 := universal_attIdx hi0 hHne hnone_notH
  exact false_of_att_consec hmax hconn hdisj hi0_att (hcs.symm ▸ hj_att)

/-- **Enriched Lemma V universal-attachment theorem (Module #105):**
Either `G` is traceable, or `Cone G` has a non-Hamiltonian longest cycle `cyc`
with universal index `i0` (`cyc i0 = none`) and an off-cycle component `H`
such that `i0 ∈ AttSet`, `none ∈ Vatt`, `none ∉ USucc`, `none ∉ WPred`, and
`none` is adjacent to every other cycle vertex. -/
theorem lemmaV_traceable_or_cone_att {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (hex : ExcessLe G 1)
    (hα : G.indepNum ≤ vertexConnectivity G + 2)
    {L : ℕ} {cyc : Fin L → Option V}
    (hmax : IsLongestCycle (Cone G) L cyc) :
    (∃ p : Fin (Fintype.card V) → V,
      Function.Injective p ∧
      (∀ i : Fin (Fintype.card V), ∀ hi : i.val + 1 < Fintype.card V,
        G.Adj (p i) (p ⟨i.val + 1, hi⟩))) ∨
    (L < Fintype.card (Option V) ∧
     (Cone G).Connected ∧
     ¬ IsPetersen (Cone G) ∧
     NotInK (Cone G) ∧
     3 ≤ vertexConnectivity (Cone G) ∧
     (Cone G).indepNum ≤ vertexConnectivity (Cone G) + 1 ∧
     ∃ (i0 : Fin L) (H : Finset (Option V)),
       cyc i0 = none ∧
       H.Nonempty ∧
       (none : Option V) ∉ H ∧
       ((Cone G).induce (H : Set (Option V))).Connected ∧
       AttIdx (Cone G) cyc H i0 ∧
       (none : Option V) ∈ Vatt (Cone G) cyc H ∧
       (none : Option V) ∉ USucc (Cone G) cyc H ∧
       (none : Option V) ∉ WPred (Cone G) cyc H ∧
       (∀ k : Fin L, k ≠ i0 → (Cone G).Adj (cyc i0) (cyc k))) := by
  rcases lemmaV_traceable_or_four_way hG hκ2 hcard3 hex hα hmax with htr | hrest
  · exact Or.inl htr
  · right
    obtain ⟨hlt, hcc, hnp, hnk, hκ3, hαc, ⟨i0, hi0⟩,
      H, hHne, hnone_notH, hHconn, hHdisj, _, _, _, _, _⟩ := hrest
    have hatt : AttIdx (Cone G) cyc H i0 := universal_attIdx hi0 hHne hnone_notH
    refine ⟨hlt, hcc, hnp, hnk, hκ3, hαc, i0, H, hi0, hHne, hnone_notH, hHconn, hatt,
      mem_Vatt.mpr ⟨i0, hatt, hi0⟩,
      universal_not_mem_USucc hmax hHconn hHdisj hi0 hHne hnone_notH,
      universal_not_mem_WPred hmax hHconn hHdisj hi0 hHne hnone_notH,
      fun k hk => universal_adj_all_cycle_ne hmax.1.2.1 hi0 hk⟩

end ProofGen.Conjecture199.BJLemmaVConeAtt
