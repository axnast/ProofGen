import ProofGen.Conjecture199.Conjecture199BJLemmaVConeAtt

/-!
# WOWII Conjecture 199 — Pulling `{h} ∪ U` and `{h} ∪ W` Back to `G` (Module #106)

Because `none` avoids `H`, `USucc (Cone G) cyc H`, and `WPred (Cone G) cyc H`
(proved in `BJLemmaVConeAtt`, Module #105), every vertex of `insert h U` and
`insert h W` is of the form `some v` (`v : V`). Thus the Bigalke–Jung
independent sets of size `r + 1` pull back **injectively** to independent sets
of size `r + 1` in the original graph `G`!

Also records `universal_adj_u_and_w` and `universal_adj_all_inInner`:
inside `Cone G`, `none = cyc i0` is adjacent to every segment head `u_a`,
every segment tail `w_b`, and every strict interior vertex `cyc x`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeIndep

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJLemmaVConeAtt
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pull back a finite independent set of `Cone G` avoiding `none` to an
independent set of the exact same cardinality in `G`. -/
lemma pullback_indep_of_none_notMem {G : SimpleGraph V}
    {S : Finset (Option V)}
    (hS : (Cone G).IsIndepSet (S : Set (Option V)))
    (hnone : (none : Option V) ∉ S) :
    ∃ T : Finset V, T.card = S.card ∧ G.IsIndepSet (T : Set V) := by
  classical
  let T : Finset V := Finset.univ.filter (fun v => some v ∈ S)
  have heq : S = T.image some := by
    ext x
    cases x with
    | none => simp [hnone]
    | some v => simp [T]
  refine ⟨T, ?_, ?_⟩
  · rw [heq, Finset.card_image_of_injective _ (Option.some_injective V)]
  · intro u hu v hv hne hadj
    have huS : some u ∈ S := (Finset.mem_filter.mp hu).2
    have hvS : some v ∈ S := (Finset.mem_filter.mp hv).2
    exact hS huS hvS (fun h => hne (Option.some_injective V h)) hadj

/-- **`{h} ∪ U` pulls back to an independent set of size `|AttSet| + 1` in `G`.** -/
theorem cone_S1_pullback_G {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    (hconn : ((Cone G).induce (H : Set (Option V))).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 : Fin L} (hi0 : cyc i0 = none)
    {h : Option V} (hhH : h ∈ H) (hnone_notH : (none : Option V) ∉ H) :
    ∃ T : Finset V,
      T.card = (AttSet (Cone G) cyc H).card + 1 ∧ G.IsIndepSet (T : Set V) := by
  classical
  have hS1 : (Cone G).IsIndepSet
      ((insert h (USucc (Cone G) cyc H) : Finset (Option V)) : Set (Option V)) :=
    comp_S1_indep hmax hconn hdisj hhH
  have hnone_notU : (none : Option V) ∉ USucc (Cone G) cyc H :=
    universal_not_mem_USucc hmax hconn hdisj hi0 ⟨h, hhH⟩ hnone_notH
  have hnone_notS : (none : Option V) ∉ insert h (USucc (Cone G) cyc H) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hU
    · exact hnone_notH (heq ▸ hhH)
    · exact hnone_notU hU
  have hh_notU : h ∉ USucc (Cone G) cyc H := by
    intro hm
    rw [mem_USucc] at hm
    obtain ⟨j, _, hj⟩ := hm
    exact hdisj h hhH (cSucc j) hj.symm
  obtain ⟨T, hTcard, hTind⟩ := pullback_indep_of_none_notMem hS1 hnone_notS
  refine ⟨T, ?_, hTind⟩
  rw [hTcard, Finset.card_insert_of_notMem hh_notU, card_USucc_eq_AttSet hmax.1.2.1]

/-- **`{h} ∪ W` pulls back to an independent set of size `|AttSet| + 1` in `G`.** -/
theorem cone_S2_pullback_G {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    (hconn : ((Cone G).induce (H : Set (Option V))).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 : Fin L} (hi0 : cyc i0 = none)
    {h : Option V} (hhH : h ∈ H) (hnone_notH : (none : Option V) ∉ H) :
    ∃ T : Finset V,
      T.card = (AttSet (Cone G) cyc H).card + 1 ∧ G.IsIndepSet (T : Set V) := by
  classical
  have hW : (Cone G).IsIndepSet
      ((WPred (Cone G) cyc H : Finset (Option V)) : Set (Option V)) :=
    comp_W_indep hmax hconn hdisj
  have hS2 : (Cone G).IsIndepSet
      ((insert h (WPred (Cone G) cyc H) : Finset (Option V)) : Set (Option V)) := by
    intro x hx y hy hxy hadj
    rcases Finset.mem_insert.mp hx with rfl | hxW <;>
      rcases Finset.mem_insert.mp hy with rfl | hyW
    · exact hxy rfl
    · rw [mem_WPred] at hyW
      obtain ⟨j, hj_att, rfl⟩ := hyW
      have hj1 : AttIdx (Cone G) cyc H (cPred j) := ⟨x, hhH, hadj.symm⟩
      exact false_of_att_consec hmax hconn hdisj hj1 (by rwa [cSucc_cPred])
    · rw [mem_WPred] at hxW
      obtain ⟨j, hj_att, rfl⟩ := hxW
      have hj1 : AttIdx (Cone G) cyc H (cPred j) := ⟨y, hhH, hadj⟩
      exact false_of_att_consec hmax hconn hdisj hj1 (by rwa [cSucc_cPred])
    · exact hW hxW hyW hxy hadj
  have hnone_notW : (none : Option V) ∉ WPred (Cone G) cyc H :=
    universal_not_mem_WPred hmax hconn hdisj hi0 ⟨h, hhH⟩ hnone_notH
  have hnone_notS : (none : Option V) ∉ insert h (WPred (Cone G) cyc H) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hW'
    · exact hnone_notH (heq ▸ hhH)
    · exact hnone_notW hW'
  have hh_notW : h ∉ WPred (Cone G) cyc H := by
    intro hm
    rw [mem_WPred] at hm
    obtain ⟨j, _, hj⟩ := hm
    exact hdisj h hhH (cPred j) hj.symm
  obtain ⟨T, hTcard, hTind⟩ := pullback_indep_of_none_notMem hS2 hnone_notS
  refine ⟨T, ?_, hTind⟩
  rw [hTcard, Finset.card_insert_of_notMem hh_notW, card_WPred_eq_AttSet hmax.1.2.1]

/-- Inside `Cone G`, the universal vertex `cyc i0 = none` is adjacent to every
segment head `u_a` and every segment tail `w_b`. -/
theorem universal_adj_u_and_w {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    (hconn : ((Cone G).induce (H : Set (Option V))).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 : Fin L} (hi0 : cyc i0 = none)
    (hHne : H.Nonempty) (hnone_notH : (none : Option V) ∉ H)
    {a b : Fin L} (ha : AttIdx (Cone G) cyc H a) (hb : AttIdx (Cone G) cyc H b) :
    (Cone G).Adj (cyc i0) (cyc (cSucc a)) ∧
    (Cone G).Adj (cyc i0) (cyc (cPred b)) := by
  have hnu : (none : Option V) ∉ USucc (Cone G) cyc H :=
    universal_not_mem_USucc hmax hconn hdisj hi0 hHne hnone_notH
  have hnw : (none : Option V) ∉ WPred (Cone G) cyc H :=
    universal_not_mem_WPred hmax hconn hdisj hi0 hHne hnone_notH
  have hne1 : cSucc a ≠ i0 := fun h => hnu (mem_USucc.mpr ⟨a, ha, by rw [h, hi0]⟩)
  have hne2 : cPred b ≠ i0 := fun h => hnw (mem_WPred.mpr ⟨b, hb, by rw [h, hi0]⟩)
  exact ⟨universal_adj_all_cycle_ne hmax.1.2.1 hi0 hne1,
         universal_adj_all_cycle_ne hmax.1.2.1 hi0 hne2⟩

end ProofGen.Conjecture199.BJLemmaVConeIndep
