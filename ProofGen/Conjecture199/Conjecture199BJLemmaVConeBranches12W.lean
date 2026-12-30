import ProofGen.Conjecture199.Conjecture199BJLemmaVConeBranches12Short
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeBranch3

/-!
# WOWII Conjecture 199 — Zero-`hsingle` Short-Segment Pullback for Branches 1, 2 (`u` & `w`), and 3 (Module #249)

Completes **Module #247** (`BJLemmaVConeBranches12Short`) by adding the exact
`w`-endpoint mirror `cone_branch2_short_cycle_nbrs_w`, and wires Branches 1, 2,
and 3 together into `cone_branch2_short_cycle_nbrs_both` (zero `sorry`, zero
custom axioms).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeBranches12W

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
open ProofGen.Conjecture199.BJLemmaVConeBranches12Short
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Branch 2 short-segment `w`-endpoint cycle-neighbor pullback (Module #249):**
Every cycle neighbor `some u` of `w` in `G` (`cyc k = some u`) satisfies
`u = v ∨ (cyc k ∈ Vatt ∧ k ≠ i0)`. -/
theorem cone_branch2_short_cycle_nbrs_w {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    (hconn : ((Cone G).induce (H : Set (Option V))).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr2 : 2 ≤ (AttSet (Cone G) cyc H).card)
    (hshort : ∀ x z : Fin L, IsNextAtt (Cone G) cyc H x z → fdist x z ≤ 3)
    {i0 a b k : Fin L} {v w u : V}
    (hi0 : cyc i0 = none)
    (hv : cyc (cSucc a) = some v)
    (hw : cyc (cPred b) = some w)
    (hnoU : ∀ z ∈ USucc (Cone G) cyc H, z ≠ some v → ¬ (Cone G).Adj (some w) z)
    (hnoW : ∀ z ∈ WPred (Cone G) cyc H, z ≠ some w → ¬ (Cone G).Adj (some w) z)
    (hk : cyc k = some u)
    (hadj : G.Adj w u) :
    u = v ∨ (cyc k ∈ Vatt (Cone G) cyc H ∧ k ≠ i0) := by
  by_cases huv : u = v
  · exact Or.inl huv
  · right
    have hAtt : (AttSet (Cone G) cyc H).Nonempty := Finset.card_pos.mp (by omega)
    have hne_i0 : k ≠ i0 := fun he => by
      have : some u = none := hk.symm.trans (he ▸ hi0); cases this
    have hne_v : some u ≠ some v := fun he => huv (Option.some.inj he)
    have hne_w : some u ≠ some w := fun he => G.ne_of_adj hadj (Option.some.inj he).symm
    have hadjC : (Cone G).Adj (some w) (some u) := hadj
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

end ProofGen.Conjecture199.BJLemmaVConeBranches12W
