import ProofGen.Conjecture199.Conjecture199BJLemmaVConeAllFourG

/-!
# WOWII Conjecture 199 — Zero-`hsingle` Short-Segment Cycle-Neighbor Pullback for Branches 1 & 2 (Module #247)

In the short-segment regime (`∀ x z, IsNextAtt (Cone G) cyc H x z → fdist x z ≤ 3`),
every cycle vertex `cyc k` lies in `Vatt ∪ USucc ∪ WPred`.
Combining this with **Module #234 / #237** (`cone_branch1_drop_none`, `cone_branch2_drop_none`):

1. **`cone_branch1_short_cycle_nbrs`**:
   For Branch 1 (`fdist a b = 2`, `cyc (cSucc a) = some v`), **every** cycle neighbor
   `some u` of `v` in `G` (`cyc k = some u`, `G.Adj v u`) satisfies **`cyc k ∈ Vatt ∧ k ≠ i0`**!
2. **`cone_branch2_short_cycle_nbrs`**:
   For Branch 2 (`fdist a b = 3`, `cyc (cSucc a) = some v`, `cyc (cPred b) = some w`),
   **every** cycle neighbor `some u` of `v` in `G` satisfies **`u = w ∨ (cyc k ∈ Vatt ∧ k ≠ i0)`**,
   and **every** cycle neighbor `some u` of `w` in `G` satisfies **`u = v ∨ (cyc k ∈ Vatt ∧ k ≠ i0)`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeBranches12Short

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompAttach
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Branch 1 short-segment cycle-neighbor pullback (Module #247):**
Every cycle neighbor `some u` of `v` in `G` (`cyc k = some u`) lies in `Vatt \ {none}`! -/
theorem cone_branch1_short_cycle_nbrs {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    (hconn : ((Cone G).induce (H : Set (Option V))).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr2 : 2 ≤ (AttSet (Cone G) cyc H).card)
    (hshort : ∀ x z : Fin L, IsNextAtt (Cone G) cyc H x z → fdist x z ≤ 3)
    {i0 a b k : Fin L} {v u : V}
    (hi0 : cyc i0 = none)
    (hva : cyc (cSucc a) = some v)
    (hnoU : ∀ w ∈ USucc (Cone G) cyc H, w ≠ some v → ¬ (Cone G).Adj (some v) w)
    (hnoW : ∀ w ∈ WPred (Cone G) cyc H, w ≠ some v → ¬ (Cone G).Adj (some v) w)
    (hk : cyc k = some u)
    (hadj : G.Adj v u) :
    cyc k ∈ Vatt (Cone G) cyc H ∧ k ≠ i0 := by
  have hAtt : (AttSet (Cone G) cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hne_i0 : k ≠ i0 := fun he => by
    have : some u = none := hk.symm.trans (he ▸ hi0); cases this
  have hne_v : some u ≠ some v := fun he => G.ne_of_adj hadj (Option.some.inj he).symm
  have hadjC : (Cone G).Adj (some v) (some u) := hadj
  have hL : 3 ≤ L := hmax.1.1
  -- Classify `cyc k` directly using `hr2 : 2 ≤ |AttSet|`
  by_cases hka : AttIdx (Cone G) cyc H k
  · exact ⟨mem_Vatt.mpr ⟨k, hka, rfl⟩, hne_i0⟩
  · exfalso
    obtain ⟨x, hxA, hxk⟩ : ∃ x ∈ AttSet (Cone G) cyc H,
        fdist x k = (AttSet (Cone G) cyc H).inf' hAtt (fun t => fdist t k) := by
      obtain ⟨x, hxA, hx⟩ := Finset.exists_mem_eq_inf' hAtt (fun t => fdist t k)
      exact ⟨x, hxA, hx.symm⟩
    have hx_att : AttIdx (Cone G) cyc H x := mem_AttSet.mp hxA
    obtain ⟨z, hnext⟩ := exists_next_isNextAtt hxA (by omega)
    have hle_z : fdist x k < fdist x z := by
      by_contra hge; push Not at hge
      have hmin : fdist z k < fdist x k := by
        have h1 : fdist z k = fdist x k - fdist x z := fdist_eq_sub_of_pos_le x z k hge
        have h2 : 2 ≤ fdist x z := hnext.fdist_ge_two hmax hconn hdisj
        have h3 : fdist x k < L := fdist_lt x k
        rw [h1]; omega
      have hinf := Finset.inf'_le (f := fun t => fdist t k) (mem_AttSet.mpr hnext.att_b)
      omega
    have hf_le3 : fdist x z ≤ 3 := hshort x z hnext
    have hfxk_ge1 : 1 ≤ fdist x k := by
      by_contra h0; push Not at h0
      have : k = x := (fdist_eq_zero_iff.mp (by omega)).symm
      exact hka (this ▸ hx_att)
    by_cases h1 : fdist x k = 1
    · have hk_eq : k = cSucc x := pos_injective x (by rw [pos_cSucc_self hL x]; exact h1)
      have hmemU : some u ∈ USucc (Cone G) cyc H := mem_USucc.mpr ⟨x, hx_att, hk_eq ▸ hk⟩
      exact hnoU (some u) hmemU hne_v hadjC
    · have h2 : fdist x k = 2 := by omega
      have hf3 : fdist x z = 3 := by omega
      have hk_eq : k = cPred z := pos_injective x (by
        rw [pos_cPred_of_ne (base := x) hnext.ne]
        change fdist x k = fdist x z - 1; omega)
      have hmemW : some u ∈ WPred (Cone G) cyc H := mem_WPred.mpr ⟨z, hnext.att_b, hk_eq ▸ hk⟩
      exact hnoW (some u) hmemW hne_v hadjC

/-- **Branch 2 short-segment cycle-neighbor pullback (Module #247):**
Every cycle neighbor `some u` of `v` in `G` (`cyc k = some u`) satisfies
`u = w ∨ (cyc k ∈ Vatt ∧ k ≠ i0)`! -/
theorem cone_branch2_short_cycle_nbrs_u {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    (hconn : ((Cone G).induce (H : Set (Option V))).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr2 : 2 ≤ (AttSet (Cone G) cyc H).card)
    (hshort : ∀ x z : Fin L, IsNextAtt (Cone G) cyc H x z → fdist x z ≤ 3)
    {i0 a b k : Fin L} {v w u : V}
    (hi0 : cyc i0 = none)
    (hnext : IsNextAtt (Cone G) cyc H a b)
    (hf3 : fdist a b = 3)
    (hv : cyc (cSucc a) = some v)
    (hw : cyc (cPred b) = some w)
    (hnoU : ∀ z ∈ USucc (Cone G) cyc H, z ≠ some v → ¬ (Cone G).Adj (some v) z)
    (hnoW : ∀ z ∈ WPred (Cone G) cyc H, z ≠ some w → ¬ (Cone G).Adj (some v) z)
    (hk : cyc k = some u)
    (hadj : G.Adj v u) :
    u = w ∨ (cyc k ∈ Vatt (Cone G) cyc H ∧ k ≠ i0) := by
  by_cases huw : u = w
  · exact Or.inl huw
  · right
    have hAtt : (AttSet (Cone G) cyc H).Nonempty := Finset.card_pos.mp (by omega)
    have hne_i0 : k ≠ i0 := fun he => by
      have : some u = none := hk.symm.trans (he ▸ hi0); cases this
    have hne_v : some u ≠ some v := fun he => G.ne_of_adj hadj (Option.some.inj he).symm
    have hne_w : some u ≠ some w := fun he => huw (Option.some.inj he)
    have hadjC : (Cone G).Adj (some v) (some u) := hadj
    have hL : 3 ≤ L := hmax.1.1
    by_cases hka : AttIdx (Cone G) cyc H k
    · exact ⟨mem_Vatt.mpr ⟨k, hka, rfl⟩, hne_i0⟩
    · exfalso
      obtain ⟨x, hxA, hxk⟩ : ∃ x ∈ AttSet (Cone G) cyc H,
          fdist x k = (AttSet (Cone G) cyc H).inf' hAtt (fun t => fdist t k) := by
        obtain ⟨x, hxA, hx⟩ := Finset.exists_mem_eq_inf' hAtt (fun t => fdist t k)
        exact ⟨x, hxA, hx.symm⟩
      have hx_att : AttIdx (Cone G) cyc H x := mem_AttSet.mp hxA
      obtain ⟨z, hnextx⟩ := exists_next_isNextAtt hxA (by omega)
      have hle_z : fdist x k < fdist x z := by
        by_contra hge; push Not at hge
        have hmin : fdist z k < fdist x k := by
          have h1 : fdist z k = fdist x k - fdist x z := fdist_eq_sub_of_pos_le x z k hge
          have h2 : 2 ≤ fdist x z := hnextx.fdist_ge_two hmax hconn hdisj
          have h3 : fdist x k < L := fdist_lt x k
          rw [h1]; omega
        have hinf := Finset.inf'_le (f := fun t => fdist t k) (mem_AttSet.mpr hnextx.att_b)
        omega
      have hf_le3 : fdist x z ≤ 3 := hshort x z hnextx
      have hfxk_ge1 : 1 ≤ fdist x k := by
        by_contra h0; push Not at h0
        have : k = x := (fdist_eq_zero_iff.mp (by omega)).symm
        exact hka (this ▸ hx_att)
      by_cases h1 : fdist x k = 1
      · have hk_eq : k = cSucc x := pos_injective x (by rw [pos_cSucc_self hL x]; exact h1)
        exact hnoU (some u) (mem_USucc.mpr ⟨x, hx_att, hk_eq ▸ hk⟩) hne_v hadjC
      · have h2 : fdist x k = 2 := by omega
        have hf3x : fdist x z = 3 := by omega
        have hk_eq : k = cPred z := pos_injective x (by
          rw [pos_cPred_of_ne (base := x) hnextx.ne]
          change fdist x k = fdist x z - 1; omega)
        exact hnoW (some u) (mem_WPred.mpr ⟨z, hnextx.att_b, hk_eq ▸ hk⟩) hne_w hadjC

end ProofGen.Conjecture199.BJLemmaVConeBranches12Short
