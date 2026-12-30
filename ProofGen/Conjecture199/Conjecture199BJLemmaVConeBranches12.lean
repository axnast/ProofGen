import ProofGen.Conjecture199.Conjecture199ConeTraceableFourWay

/-!
# WOWII Conjecture 199 — Zero-`hsingle` Branches 1 & 2 (`fdist = 2, 3`) in `Cone G` (Module #234)

Directly bridges **Branch 1** (isolated length-1 segment, `fdist a b = 2`) and
**Branch 2** (isolated length-2 segment, `fdist a b = 3`) of
`ConeTraceableFourWay.lemmaV_unconditional_exact_split` (Module #109) to the
original graph `G = Cone G - {none}`:

1. **`cone_branch1_drop_none`**:
   For `IsNextAtt (Cone G) cyc H a b`, `fdist a b = 2`, `cSucc a = cPred b`,
   `hi0 : cyc i0 = none`, `hi0_att : AttIdx (Cone G) cyc H i0`:
   - `cSucc a ≠ i0`,
   - `cyc (cSucc a) = some v` for some `v : V`,
   - `cSucc a ∈ B ∩ C`,
   - `v` has NO `H`-neighbor, NO other `USucc`-neighbor, NO other `WPred`-neighbor!
2. **`cone_branch2_drop_none`**:
   For `IsNextAtt (Cone G) cyc H a b`, `fdist a b = 3`, `cSucc (cSucc a) = cPred b`,
   `(Cone G).Adj (cyc (cSucc a)) (cyc (cPred b))`, `hi0 : cyc i0 = none`,
   `hi0_att : AttIdx (Cone G) cyc H i0`:
   - `cSucc a ≠ i0` and `cPred b ≠ i0`,
   - `cyc (cSucc a) = some v` and `cyc (cPred b) = some w` with `G.Adj v w`,
   - neither `some v` nor `some w` hits `H`,
   - `some v` has NO other `USucc`-neighbor and `some w` has NO other `WPred`-neighbor!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeBranches12

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Branch 1 (`fdist a b = 2`) pullback to `G = Cone G - {none}` (Module #234).** -/
theorem cone_branch1_drop_none {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    {i0 a b : Fin L}
    (hi0 : cyc i0 = none)
    (hi0_att : AttIdx (Cone G) cyc H i0)
    (hnext : IsNextAtt (Cone G) cyc H a b)
    (hf2 : fdist a b = 2)
    (heq : cSucc a = cPred b)
    (hnoH : ∀ h ∈ H, ¬ (Cone G).Adj (cyc (cSucc a)) h)
    (hnoU : ∀ u ∈ USucc (Cone G) cyc H, u ≠ cyc (cSucc a) →
      ¬ (Cone G).Adj (cyc (cSucc a)) u)
    (hnoW : ∀ w ∈ WPred (Cone G) cyc H, w ≠ cyc (cPred b) →
      ¬ (Cone G).Adj (cyc (cSucc a)) w) :
    ∃ v : V,
      cSucc a ≠ i0 ∧
      cyc (cSucc a) = some v ∧
      cSucc a ∈ (AttSet (Cone G) cyc H).image (@cSucc L) ∩
                (AttSet (Cone G) cyc H).image (@cPred L) ∧
      (∀ h ∈ H, ¬ (Cone G).Adj (some v) h) ∧
      (∀ u ∈ USucc (Cone G) cyc H, u ≠ some v → ¬ (Cone G).Adj (some v) u) ∧
      (∀ w ∈ WPred (Cone G) cyc H, w ≠ some v → ¬ (Cone G).Adj (some v) w) := by
  have hL : 3 ≤ L := hmax.1.1
  have hne_i0 : cSucc a ≠ i0 := by
    intro h
    have h1 : pos a i0 = 1 := by rw [← h]; exact pos_cSucc_self hL a
    have hm := hnext.min hi0_att (fun he => by rw [he, pos_self] at h1; omega)
    change fdist a b ≤ pos a i0 at hm; omega
  have hne_none : cyc (cSucc a) ≠ none := fun h => hne_i0 (hmax.1.2.1 (h.trans hi0.symm))
  obtain ⟨v, hv⟩ : ∃ v : V, cyc (cSucc a) = some v := by
    cases h : cyc (cSucc a) with
    | none => exact absurd h hne_none
    | some v => exact ⟨v, rfl⟩
  have hmem : cSucc a ∈ (AttSet (Cone G) cyc H).image (@cSucc L) ∩
      (AttSet (Cone G) cyc H).image (@cPred L) :=
    Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_a),
       heq ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b)⟩
  refine ⟨v, hne_i0, hv, hmem, ?_, ?_, ?_⟩
  · intro h hh; rw [← hv]; exact hnoH h hh
  · intro u hu hne; rw [← hv] at hne ⊢; exact hnoU u hu hne
  · intro w hw hne; rw [← hv] at hne ⊢; exact hnoW w hw (heq ▸ hne)

/-- **Branch 2 (`fdist a b = 3`) pullback to `G = Cone G - {none}` (Module #234).** -/
theorem cone_branch2_drop_none {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    {i0 a b : Fin L}
    (hi0 : cyc i0 = none)
    (hi0_att : AttIdx (Cone G) cyc H i0)
    (hnext : IsNextAtt (Cone G) cyc H a b)
    (hf3 : fdist a b = 3)
    (hadj_uw : (Cone G).Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hnoHu : ∀ h ∈ H, ¬ (Cone G).Adj (cyc (cSucc a)) h)
    (hnoHw : ∀ h ∈ H, ¬ (Cone G).Adj (cyc (cPred b)) h)
    (hnoU : ∀ u ∈ USucc (Cone G) cyc H, u ≠ cyc (cSucc a) →
      ¬ (Cone G).Adj (cyc (cSucc a)) u)
    (hnoW : ∀ w ∈ WPred (Cone G) cyc H, w ≠ cyc (cPred b) →
      ¬ (Cone G).Adj (cyc (cPred b)) w) :
    ∃ v w : V,
      cSucc a ≠ i0 ∧ cPred b ≠ i0 ∧
      cyc (cSucc a) = some v ∧ cyc (cPred b) = some w ∧
      G.Adj v w ∧
      (∀ h ∈ H, ¬ (Cone G).Adj (some v) h) ∧
      (∀ h ∈ H, ¬ (Cone G).Adj (some w) h) ∧
      (∀ u ∈ USucc (Cone G) cyc H, u ≠ some v → ¬ (Cone G).Adj (some v) u) ∧
      (∀ z ∈ WPred (Cone G) cyc H, z ≠ some w → ¬ (Cone G).Adj (some w) z) := by
  have hL : 3 ≤ L := hmax.1.1
  have hu_ne_i0 : cSucc a ≠ i0 := by
    intro h
    have h1 : pos a i0 = 1 := by rw [← h]; exact pos_cSucc_self hL a
    have hm := hnext.min hi0_att (fun he => by rw [he, pos_self] at h1; omega)
    change fdist a b ≤ pos a i0 at hm; omega
  have hw_ne_i0 : cPred b ≠ i0 := by
    intro h
    have h1 : pos a i0 = 2 := by
      rw [← h, pos_cPred_of_ne (base := a) hnext.ne]
      change fdist a b - 1 = 2; omega
    have hm := hnext.min hi0_att (fun he => by rw [he, pos_self] at h1; omega)
    change fdist a b ≤ pos a i0 at hm; omega
  have hu_ne_none : cyc (cSucc a) ≠ none := fun h => hu_ne_i0 (hmax.1.2.1 (h.trans hi0.symm))
  have hw_ne_none : cyc (cPred b) ≠ none := fun h => hw_ne_i0 (hmax.1.2.1 (h.trans hi0.symm))
  obtain ⟨v, hv⟩ : ∃ v : V, cyc (cSucc a) = some v := by
    cases h : cyc (cSucc a) with
    | none => exact absurd h hu_ne_none
    | some v => exact ⟨v, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : V, cyc (cPred b) = some w := by
    cases h : cyc (cPred b) with
    | none => exact absurd h hw_ne_none
    | some w => exact ⟨w, rfl⟩
  have hvw : G.Adj v w := by rwa [hv, hw] at hadj_uw
  refine ⟨v, w, hu_ne_i0, hw_ne_i0, hv, hw, hvw, ?_, ?_, ?_, ?_⟩
  · intro h hh; rw [← hv]; exact hnoHu h hh
  · intro h hh; rw [← hw]; exact hnoHw h hh
  · intro u hu hne; rw [← hv] at hne ⊢; exact hnoU u hu hne
  · intro z hz hne; rw [← hw] at hne ⊢; exact hnoW z hz hne

end ProofGen.Conjecture199.BJLemmaVConeBranches12
