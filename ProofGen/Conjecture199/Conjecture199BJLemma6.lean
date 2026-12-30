import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1
import ProofGen.Conjecture199.Conjecture199BJLemma4_6
import ProofGen.Conjecture199.Conjecture199BJLemma10

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Lemma 6 (Module #37)

100% self-contained, unconditional Lean 4 formalization of **Bigalke–Jung (1979) Lemma 6**
(forward & backward forms, proved purely from **Modules #24, #26, #27**):

Let `cyc : Fin L → V` be a longest cycle with `h ∉ range cyc`, `V_att = {k | h ~ cyc k}`,
`v₁ = cyc 0`, `u₁ = cyc 1`, and `α(G) ≤ |V_att| + 1`.

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`ysucc_has_nbr_in_U_after_or_u1` (`BJ Lemma 6`, forward form):**
   If `G.Adj u₁ (cyc y)` (`1 ≤ y`, `y + 1 < L`) and `y, y + 1 ∉ V_att`, then
   **`∃ q ∈ V_att, (q.val = 0 ∨ y < q.val) ∧ G.Adj (cyc (y + 1)) (cyc (cSucc q))`**!
2. **`ysucc_has_nbr_in_U_strictly_after`:**
   If in addition `¬ G.Adj u₁ (cyc (y + 1))`, then
   **`∃ q ∈ V_att, y < q.val ∧ G.Adj (cyc (y + 1)) (cyc (cSucc q))`**!
3. **`ypred_has_nbr_in_U_before_or_u1` (`BJ Lemma 6`, backward form):**
   If `G.Adj u₁ (cyc (y + 1))` (`1 < y`, `y + 1 < L`) and `y, y + 1 ∉ V_att`, then
   **`∃ q ∈ V_att, q.val ≤ y ∧ G.Adj (cyc y) (cyc (cSucc q))`**!
   (Note: in particular for `y + 1 = wₖ`, `qₖ = wₖ⁻` has a neighbor in `{u₁, u₂, …, uₖ}`!)

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJLemma6

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJLemma4_6
open ProofGen.Conjecture199.BJLemma10

variable {V : Type*}

/-- **`BJ Lemma 6` (Forward Form):**
If `u₁ ~ cyc y` (`1 ≤ y`, `y + 1 < L`) and `y, y + 1 ∉ V_att`, then under `α ≤ |V_att| + 1`,
`cyc (y + 1)` has a neighbor `cyc (cSucc q)` with `q ∈ V_att` and `(q = 0 ∨ y < q)`. -/
theorem ysucc_has_nbr_in_U_after_or_u1 [DecidableEq V] {G : SimpleGraph V} {L y : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hy_ge : 1 ≤ y) (hy_lt : y + 1 < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hy_not : ¬ G.Adj h (cyc ⟨y, by omega⟩))
    (hy1_not : ¬ G.Adj h (cyc ⟨y + 1, hy_lt⟩))
    (hu1y : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y, by omega⟩)) :
    ∃ q ∈ V_att, (q.val = 0 ∨ y < q.val) ∧ G.Adj (cyc ⟨y + 1, hy_lt⟩) (cyc (cSucc q)) := by
  by_contra hno
  push_neg at hno
  let U := V_att.image (fun k => cyc (cSucc k))
  obtain ⟨hU_ind, hU_card⟩ := indep_insert_h_U hmax hh_out V_att hV_att
  let z := cyc ⟨y + 1, hy_lt⟩
  have hz_not : z ∉ insert h U := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hzU
    · exact hh_out _ heq
    · obtain ⟨q, hqV, hqeq⟩ := Finset.mem_image.mp hzU
      have hc : cSucc q = ⟨y + 1, hy_lt⟩ := hmax.1.2.1 hqeq
      have hq_eq : q = ⟨y, by omega⟩ := by
        have := congrArg cPred hc; rw [cPred_cSucc] at this; rw [this]
        exact Fin.ext (by
          change (y + 1 + L - 1) % L = y
          rw [show y + 1 + L - 1 = y + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)])
      exact hy_not (hq_eq ▸ (hV_att q).mp hqV)
  have hno_zU : ∀ u ∈ U, ¬ G.Adj z u := by
    intro u hu hzu
    obtain ⟨q, hqV, rfl⟩ := Finset.mem_image.mp hu
    have hq_adj : G.Adj h (cyc q) := (hV_att q).mp hqV
    by_cases hq_out : q.val = 0 ∨ y < q.val
    · exact hno q hqV hq_out hzu
    · have hq_ge : 1 ≤ q.val := by omega
      have hq_lt : q.val < y := by
        by_contra hge
        have hqy : q = ⟨y, by omega⟩ := Fin.ext (by simp only; omega)
        exact hy_not (hqy ▸ hq_adj)
      have hq1_lt : q.val + 1 < L := by omega
      have hc : cSucc q = ⟨q.val + 1, hq1_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hq1_lt)
      rw [hc] at hzu
      exact no_edge_ysucc_to_u_before_of_u1_adj hmax hh_out hq_ge hq_lt hy_lt hv1 hq_adj hu1y hzu
  have hind : G.IsIndepSet ((insert z (insert h U) : Finset V) : Set V) := by
    intro a ha b hb hne hadj
    rcases Finset.mem_insert.mp ha with rfl | haU
    · rcases Finset.mem_insert.mp hb with rfl | hbU
      · exact hne rfl
      · rcases Finset.mem_insert.mp hbU with rfl | hbU'
        · exact hy1_not hadj.symm
        · exact hno_zU b hbU' hadj
    · rcases Finset.mem_insert.mp hb with rfl | hbU
      · rcases Finset.mem_insert.mp haU with rfl | haU'
        · exact hy1_not hadj
        · exact hno_zU a haU' hadj.symm
      · exact hU_ind haU hbU hne hadj
  have hle := halpha (insert z (insert h U)) hind
  rw [Finset.card_insert_of_notMem hz_not, hU_card] at hle
  omega

/-- **`BJ Lemma 6` (Strictly After Form):**
If in addition `¬ G.Adj u₁ (cyc (y + 1))`, then `cyc (y + 1)` has a neighbor `cyc (cSucc q)`
with `q ∈ V_att` and **`y < q`**. -/
theorem ysucc_has_nbr_in_U_strictly_after [DecidableEq V] {G : SimpleGraph V} {L y : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hy_ge : 1 ≤ y) (hy_lt : y + 1 < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hy_not : ¬ G.Adj h (cyc ⟨y, by omega⟩))
    (hy1_not : ¬ G.Adj h (cyc ⟨y + 1, hy_lt⟩))
    (hu1y : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y, by omega⟩))
    (hu1y1_not : ¬ G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y + 1, hy_lt⟩)) :
    ∃ q ∈ V_att, y < q.val ∧ G.Adj (cyc ⟨y + 1, hy_lt⟩) (cyc (cSucc q)) := by
  obtain ⟨q, hqV, hq_pos, hadj⟩ := ysucc_has_nbr_in_U_after_or_u1 hmax hh_out hy_ge hy_lt
    V_att hV_att halpha hv1 hy_not hy1_not hu1y
  rcases hq_pos with hq0 | hqgt
  · have hc : cSucc q = ⟨1, by omega⟩ := Fin.ext (by
      change (q.val + 1) % L = 1; rw [hq0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
    rw [hc] at hadj
    exact absurd hadj.symm hu1y1_not
  · exact ⟨q, hqV, hqgt, hadj⟩

/-- **`BJ Lemma 6` (Backward Form):**
If `u₁ ~ cyc (y + 1)` (`1 < y`, `y + 1 < L`) and `y, y + 1 ∉ V_att`, then under `α ≤ |V_att| + 1`,
`cyc y` has a neighbor `cyc (cSucc q)` with `q ∈ V_att` and **`q ≤ y`**. -/
theorem ypred_has_nbr_in_U_before_or_u1 [DecidableEq V] {G : SimpleGraph V} {L y : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hy_gt : 1 < y) (hy_lt : y + 1 < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hy_prev_not : ¬ G.Adj h (cyc ⟨y - 1, by omega⟩))
    (hy_not : ¬ G.Adj h (cyc ⟨y, by omega⟩))
    (hy1_not : ¬ G.Adj h (cyc ⟨y + 1, hy_lt⟩))
    (hu1y1 : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y + 1, hy_lt⟩)) :
    ∃ q ∈ V_att, q.val ≤ y ∧ G.Adj (cyc ⟨y, by omega⟩) (cyc (cSucc q)) := by
  by_contra hno
  push_neg at hno
  let U := V_att.image (fun k => cyc (cSucc k))
  obtain ⟨hU_ind, hU_card⟩ := indep_insert_h_U hmax hh_out V_att hV_att
  let z := cyc ⟨y, by omega⟩
  have hz_not : z ∉ insert h U := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hzU
    · exact hh_out _ heq
    · obtain ⟨q, hqV, hqeq⟩ := Finset.mem_image.mp hzU
      have hc : cSucc q = ⟨y, by omega⟩ := hmax.1.2.1 hqeq
      have hq_eq : q = ⟨y - 1, by omega⟩ := by
        have := congrArg cPred hc; rw [cPred_cSucc] at this; rw [this]
        exact Fin.ext (by
          change (y + L - 1) % L = y - 1
          rw [show y + L - 1 = (y - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)])
      exact hy_prev_not (hq_eq ▸ (hV_att q).mp hqV)
  have hno_zU : ∀ u ∈ U, ¬ G.Adj z u := by
    intro u hu hzu
    obtain ⟨q, hqV, rfl⟩ := Finset.mem_image.mp hu
    have hq_adj : G.Adj h (cyc q) := (hV_att q).mp hqV
    have hqL := q.isLt
    by_cases hq_le : q.val ≤ y
    · exact hno q hqV hq_le hzu
    · have hq_ge : y + 1 ≤ q.val := by omega
      have hq1_lt : q.val + 1 < L := by
        by_contra hge
        have hc : cSucc q = ⟨0, by omega⟩ := Fin.ext (by
          change (q.val + 1) % L = 0; rw [show q.val + 1 = L by omega, Nat.mod_self])
        exact no_consec_attach_of_longest hmax hh_out hq_adj (hc ▸ hv1)
      have hc : cSucc q = ⟨q.val + 1, hq1_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hq1_lt)
      rw [hc] at hzu
      exact no_edge_ypred_to_u_after_of_u1_adj hmax hh_out hy_gt hq_ge hq1_lt hv1 hq_adj hu1y1 hzu
  have hind : G.IsIndepSet ((insert z (insert h U) : Finset V) : Set V) := by
    intro a ha b hb hne hadj
    rcases Finset.mem_insert.mp ha with rfl | haU
    · rcases Finset.mem_insert.mp hb with rfl | hbU
      · exact hne rfl
      · rcases Finset.mem_insert.mp hbU with rfl | hbU'
        · exact hy_not hadj.symm
        · exact hno_zU b hbU' hadj
    · rcases Finset.mem_insert.mp hb with rfl | hbU
      · rcases Finset.mem_insert.mp haU with rfl | haU'
        · exact hy_not hadj
        · exact hno_zU a haU' hadj.symm
      · exact hU_ind haU hbU hne hadj
  have hle := halpha (insert z (insert h U)) hind
  rw [Finset.card_insert_of_notMem hz_not, hU_card] at hle
  omega

end ProofGen.Conjecture199.BJLemma6