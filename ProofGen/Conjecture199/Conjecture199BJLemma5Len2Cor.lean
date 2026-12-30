import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1
import ProofGen.Conjecture199.Conjecture199BJLemma5Len2

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) `|L₁| = 2` Corollaries (Module #33)

100% self-contained, unconditional Lean 4 formalization extending
`Conjecture199BJLemma5Len2.lean` (Module #32), proved purely in `[propext, Quot.sound]`
(zero `sorry`, zero `Classical.choice`, zero custom axioms):

Suppose `|L₁| = 2` (`v₁ = cyc 0, u₁ = cyc 1, w₁ = cyc 2, v₂ = cyc 3, u₂ = cyc 4`)
and **`G.Adj w₁ u₂`**:
1. **`u1_nbr_not_succ_or_pred_att`:**
   For every attachment `q ∈ V_att` (`q ≠ 0, q ≠ 3`), `u₁` is adjacent to **neither**
   `cyc (cSucc q)` (by Lemma 1) **nor** `cyc (cPred q)` (by Module #32)!
2. **`u1_nbr_forces_seg_len_ge_three`:**
   If `u₁` is adjacent to ANY vertex `cyc k` strictly between two consecutive
   attachments `cyc q₁` and `cyc q₂` (`3 ≤ q₁ < k < q₂ < L`), then **`q₁ + 4 ≤ q₂`**
   (i.e. the open segment `(q₁, q₂)` contains **at least 3 vertices**)!
3. **`no_edge_u1_to_seg_len_le_two`:**
   Contrapositive: for any segment `(q₁, q₂)` with `3 ≤ q₁ < q₂ < L` and `q₂ ≤ q₁ + 3`
   (`|Lᵢ| ≤ 2`), `u₁` has **NO edge to any vertex strictly inside `(q₁, q₂)`**!
4. **`no_edge_w1_to_other_U_of_len2_u1_wr`:**
   Mirror via reversing the cycle orientation: if `|L₁| = 2` and `G.Adj u₁ wᵣ`
   (`G.Adj (cyc 1) (cyc (L - 1))`), then **`w₁` has NO edge to `U \ {u₁}`**!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJLemma5Len2Cor

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJLemma5Len2

variable {V : Type*}

/-- **`u₁` has no neighbor in `(U \ {u₁}) ∪ (W \ {w₁})` when `|L₁| = 2` and `w₁ ~ u₂`.** -/
theorem u1_nbr_not_succ_or_pred_att {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hL5 : 5 < L)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨3, by omega⟩))
    (hnone : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ 2 → ¬ G.Adj h (cyc k))
    (hw1u2 : G.Adj (cyc ⟨2, by omega⟩) (cyc ⟨4, by omega⟩))
    {q : Fin L} (hq_adj : G.Adj h (cyc q))
    (hq_ne0 : q ≠ ⟨0, by omega⟩) (hq_ne3 : q ≠ ⟨3, by omega⟩) :
    ¬ G.Adj (cyc ⟨1, by omega⟩) (cyc (cSucc q)) ∧
    ¬ G.Adj (cyc ⟨1, by omega⟩) (cyc (cPred q)) := by
  refine ⟨?_, no_edge_u1_to_other_W_of_len2_w1_u2 hmax hh_out hL5 hv1 hv2 hnone hw1u2 hq_adj hq_ne3⟩
  have hsucc0 : cSucc (⟨0, by omega⟩ : Fin L) = ⟨1, by omega⟩ := Fin.ext (by
    change (0 + 1) % L = 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
  intro hbad
  exact no_edge_between_succs_of_longest hmax hh_out (Ne.symm hq_ne0) hv1 hq_adj
    (by rw [hsucc0]; exact hbad)

/-- **Any segment containing a neighbor of `u₁` (outside `L₁`) has length `≥ 3`!** -/
theorem u1_nbr_forces_seg_len_ge_three {G : SimpleGraph V} {L q₁ q₂ k : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ j : Fin L, cyc j ≠ h)
    (hL5 : 5 < L)
    (hq1_ge : 3 ≤ q₁) (hk_gt : q₁ < k) (hk_lt : k < q₂) (hq2_lt : q₂ < L)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨3, by omega⟩))
    (hnone : ∀ j : Fin L, 1 ≤ j.val → j.val ≤ 2 → ¬ G.Adj h (cyc j))
    (hw1u2 : G.Adj (cyc ⟨2, by omega⟩) (cyc ⟨4, by omega⟩))
    (hq1_adj : G.Adj h (cyc ⟨q₁, by omega⟩))
    (hq2_adj : G.Adj h (cyc ⟨q₂, hq2_lt⟩))
    (hu1k : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨k, by omega⟩)) :
    q₁ + 4 ≤ q₂ := by
  have hk_ne_succ : k ≠ q₁ + 1 := by
    intro heq
    have hsucc0 : cSucc (⟨0, by omega⟩ : Fin L) = ⟨1, by omega⟩ := Fin.ext (by
      change (0 + 1) % L = 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
    have hsucc_q1 : cSucc (⟨q₁, by omega⟩ : Fin L) = ⟨k, by omega⟩ := Fin.ext (by
      change (q₁ + 1) % L = k; rw [Nat.mod_eq_of_lt (by omega)]; exact heq.symm)
    have hne : (⟨0, by omega⟩ : Fin L) ≠ ⟨q₁, by omega⟩ := by
      intro h0; have := congrArg Fin.val h0; simp at this; omega
    exact no_edge_between_succs_of_longest hmax hh_out hne hv1 hq1_adj
      (by rw [hsucc0, hsucc_q1]; exact hu1k)
  have hk_ne_pred : k + 1 ≠ q₂ := by
    intro heq
    have hpred_q2 : cPred (⟨q₂, hq2_lt⟩ : Fin L) = ⟨k, by omega⟩ := Fin.ext (by
      change (q₂ + L - 1) % L = k
      rw [show q₂ + L - 1 = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have hne3 : (⟨q₂, hq2_lt⟩ : Fin L) ≠ ⟨3, by omega⟩ := by
      intro h3; have := congrArg Fin.val h3; simp at this; omega
    exact no_edge_u1_to_other_W_of_len2_w1_u2 hmax hh_out hL5 hv1 hv2 hnone hw1u2 hq2_adj hne3
      (by rw [hpred_q2]; exact hu1k)
  omega

/-- **No edge from `u₁` to the interior of any segment `Lᵢ` (`i ≥ 2`) with `|Lᵢ| ≤ 2`.** -/
theorem no_edge_u1_to_seg_len_le_two {G : SimpleGraph V} {L q₁ q₂ k : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ j : Fin L, cyc j ≠ h)
    (hL5 : 5 < L)
    (hq1_ge : 3 ≤ q₁) (hq2_le : q₂ ≤ q₁ + 3) (hq2_lt : q₂ < L)
    (hk_gt : q₁ < k) (hk_lt : k < q₂)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨3, by omega⟩))
    (hnone : ∀ j : Fin L, 1 ≤ j.val → j.val ≤ 2 → ¬ G.Adj h (cyc j))
    (hw1u2 : G.Adj (cyc ⟨2, by omega⟩) (cyc ⟨4, by omega⟩))
    (hq1_adj : G.Adj h (cyc ⟨q₁, by omega⟩))
    (hq2_adj : G.Adj h (cyc ⟨q₂, hq2_lt⟩)) :
    ¬ G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨k, by omega⟩) := by
  intro hu1k
  have := u1_nbr_forces_seg_len_ge_three hmax hh_out hL5 hq1_ge hk_gt hk_lt hq2_lt
    hv1 hv2 hnone hw1u2 hq1_adj hq2_adj hu1k
  omega

/-- **Mirror of Module #32 (`|L₁| = 2`, `u₁ ~ wᵣ` ⇒ `w₁` has no edge to `U \ {u₁}`):**
Proved cleanly by the involutive cycle reversal `phi i = (3 + L - i) % L` sending
`v₂ ↦ 0, w₁ ↦ 1, u₁ ↦ 2, v₁ ↦ 3, wᵣ ↦ 4`! -/
theorem no_edge_w1_to_other_U_of_len2_u1_wr {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hL5 : 5 < L)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨3, by omega⟩))
    (hnone : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ 2 → ¬ G.Adj h (cyc k))
    (hu1wr : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨L - 1, by omega⟩))
    {q : Fin L} (hq_adj : G.Adj h (cyc q)) (hq_ne0 : q ≠ ⟨0, by omega⟩) :
    ¬ G.Adj (cyc ⟨2, by omega⟩) (cyc (cSucc q)) := by
  let phi : Fin L → Fin L := fun i => ⟨(3 + L - i.val) % L, Nat.mod_lt _ (by omega)⟩
  have hphi_inj : Function.Injective phi := by
    intro a b hab
    have hval : (3 + L - a.val) % L = (3 + L - b.val) % L := congrArg Fin.val hab
    have ha := a.isLt; have hb := b.isLt
    apply Fin.ext
    by_cases h1 : a.val ≤ 3 <;> by_cases h2 : b.val ≤ 3
    · rw [show 3 + L - a.val = (3 - a.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : 3 - a.val < L),
          show 3 + L - b.val = (3 - b.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : 3 - b.val < L)] at hval; omega
    · rw [show 3 + L - a.val = (3 - a.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : 3 - a.val < L),
          Nat.mod_eq_of_lt (by omega : 3 + L - b.val < L)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega : 3 + L - a.val < L),
          show 3 + L - b.val = (3 - b.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : 3 - b.val < L)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega : 3 + L - a.val < L),
          Nat.mod_eq_of_lt (by omega : 3 + L - b.val < L)] at hval; omega
  have hphi_inv : ∀ i : Fin L, phi (phi i) = i := by
    intro i; have hi := i.isLt
    apply Fin.ext
    change (3 + L - (3 + L - i.val) % L) % L = i.val
    by_cases hle : i.val ≤ 3
    · rw [show 3 + L - i.val = (3 - i.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : 3 - i.val < L),
          show 3 + L - (3 - i.val) = i.val + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hi]
    · rw [Nat.mod_eq_of_lt (by omega : 3 + L - i.val < L),
          show 3 + L - (3 + L - i.val) = i.val by omega, Nat.mod_eq_of_lt hi]
  let cycR : Fin L → V := fun i => cyc (phi i)
  have hcycR : IsCycleEmb G L cycR := by
    refine ⟨hmax.1.1, hmax.1.2.1.comp hphi_inj, fun i => ?_⟩
    have hi := i.isLt
    have hnext : cSucc (phi (cSucc i)) = phi i := by
      apply Fin.ext
      change ((3 + L - (i.val + 1) % L) % L + 1) % L = (3 + L - i.val) % L
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod]; congr 1; omega
      · have : i.val + 1 = L := by omega
        rw [this, Nat.mod_self, Nat.sub_zero, Nat.mod_add_mod,
            show 3 + L + 1 = (3 + L - i.val) + L by omega, Nat.add_mod_right]
    dsimp only [cycR]; rw [← hnext]; exact (hmax.1.2.2 _).symm
  have hmaxR : IsLongestCycle G L cycR := ⟨hcycR, hmax.2⟩
  have hphi_0 : phi ⟨0, by omega⟩ = ⟨3, by omega⟩ := Fin.ext (by
    change (3 + L - 0) % L = 3; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
  have hphi_1 : phi ⟨1, by omega⟩ = ⟨2, by omega⟩ := Fin.ext (by
    change (3 + L - 1) % L = 2
    rw [show 3 + L - 1 = 2 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
  have hphi_2 : phi ⟨2, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by
    change (3 + L - 2) % L = 1
    rw [show 3 + L - 2 = 1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
  have hphi_3 : phi ⟨3, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by
    change (3 + L - 3) % L = 0; rw [show 3 + L - 3 = L by omega, Nat.mod_self])
  have hphi_4 : phi ⟨4, by omega⟩ = ⟨L - 1, by omega⟩ := Fin.ext (by
    change (3 + L - 4) % L = L - 1
    rw [show 3 + L - 4 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)])
  have hv1R : G.Adj h (cycR ⟨0, by omega⟩) := by dsimp only [cycR]; rw [hphi_0]; exact hv2
  have hv2R : G.Adj h (cycR ⟨3, by omega⟩) := by dsimp only [cycR]; rw [hphi_3]; exact hv1
  have hnoneR : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ 2 → ¬ G.Adj h (cycR k) := by
    intro k hk1 hk2
    have hcases : k = ⟨1, by omega⟩ ∨ k = ⟨2, by omega⟩ := by
      by_cases h1 : k.val = 1
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext (by simp only; omega))
    rcases hcases with heq | heq
    · rw [heq]; dsimp only [cycR]; rw [hphi_1]; exact hnone ⟨2, by omega⟩ (by simp) (by simp)
    · rw [heq]; dsimp only [cycR]; rw [hphi_2]; exact hnone ⟨1, by omega⟩ (by simp) (by simp)
  have hw1u2R : G.Adj (cycR ⟨2, by omega⟩) (cycR ⟨4, by omega⟩) := by
    dsimp only [cycR]; rw [hphi_2, hphi_4]; exact hu1wr
  let qR := phi q
  have hqR_adj : G.Adj h (cycR qR) := by dsimp only [cycR, qR]; rw [hphi_inv]; exact hq_adj
  have hqR_ne3 : qR ≠ ⟨3, by omega⟩ := by
    intro heq
    have := congrArg phi heq
    rw [hphi_inv, hphi_3] at this
    exact hq_ne0 this
  have hpred_eq : phi (cPred qR) = cSucc q := by
    have hqL := q.isLt
    apply Fin.ext
    change (3 + L - ((3 + L - q.val) % L + L - 1) % L) % L = (q.val + 1) % L
    by_cases hq_le3 : q.val ≤ 3
    · have h1 : (3 + L - q.val) % L = 3 - q.val := by
        rw [show 3 + L - q.val = (3 - q.val) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      by_cases hq3 : q.val = 3
      · rw [hq3, Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
            show 3 + L - (L - 1) = 4 by omega, Nat.mod_eq_of_lt (by omega : 4 < L)]
      · rw [show 3 - q.val + L - 1 = (2 - q.val) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : 2 - q.val < L),
            show 3 + L - (2 - q.val) = (q.val + 1) + L by omega, Nat.add_mod_right]
    · have h1 : (3 + L - q.val) % L = 3 + L - q.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, show 3 + L - q.val + L - 1 = (2 + L - q.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : 2 + L - q.val < L)]
      by_cases hql : q.val + 1 = L
      · rw [show 2 + L - q.val = 3 by omega, show 3 + L - 3 = L by omega, Nat.mod_self,
            hql, Nat.mod_self]
      · rw [show 3 + L - (2 + L - q.val) = q.val + 1 by omega]
  have hres := no_edge_u1_to_other_W_of_len2_w1_u2 hmaxR (fun k => hh_out _) hL5
    hv1R hv2R hnoneR hw1u2R hqR_adj hqR_ne3
  dsimp only [cycR] at hres
  rwa [hphi_1, hpred_eq] at hres

end ProofGen.Conjecture199.BJLemma5Len2Cor