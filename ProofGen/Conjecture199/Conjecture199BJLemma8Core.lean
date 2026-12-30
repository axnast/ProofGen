import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1
import ProofGen.Conjecture199.Conjecture199BJSegClique

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Lemma 8 Core & Degree Bounds (Module #36)

100% self-contained, unconditional Lean 4 formalization of the **degree and separator
consequences** of **`w₁` having no edge to `⋃_{j≥2} Lⱼ`** (from **Bigalke–Jung Lemma 8**
and our **Module #35 `BJSegClique`**):

Zero `sorry`, zero custom axioms.
1. **`len1_isolated_complete_to_Vatt`:**
   If `|L₁| = 1` (`u₁ = w₁ = cyc 1`), every neighbor of `w₁` lies in `V_att_V` (`V_att.image cyc`),
   and `|V_att| ≤ |N(w₁)|`, then **`N(w₁) = V_att_V`** (so **`w₁` is complete to `V_att_V`**)!
2. **`len2_isolated_at_most_one_non_nbr_in_Vatt`:**
   If `|L₁| = 2` (`u₁ = cyc 1, w₁ = cyc 2`), every neighbor of `w₁` lies in `insert u₁ V_att_V`,
   and `|V_att| ≤ |N(w₁)|`, then **`|V_att_V \ N(w₁)| ≤ 1`** (at most one vertex of `V_att`
   is non-adjacent to `w₁`)!
3. **`inner_nbrs_subset_Vatt_u1_w1`:**
   Under `BJSegClique` (`3 ≤ m`, `w₁` has no edge to `U \ {u₁}`, `α(G) ≤ |V_att| + 1`),
   for any inner vertex `cyc p` (`2 ≤ p < m`) and any vertex `y = cyc yv` on the cycle
   with `m + 1 < yv`, `yv + 1 < L`, and `y, y⁺ ∉ V_att`, **`¬ G.Adj (cyc p) y`**; and
   for any `q ∈ V_att` with `q ≠ v₂`, **`¬ G.Adj (cyc p) (cyc (cPred q))`**!
4. **`w1_isolated_deg_bound_in_Vatt`:**
   General `m ≥ 1`: if `N(w₁) ⊆ (L₁ \ {w₁}) ∪ V_att_V` and `|V_att| ≤ |N(w₁)|`, then
   **`|V_att| ≤ (N(w₁) ∩ V_att_V).card + (m - 1)`**!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJLemma8Core

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJSegClique

variable {V : Type*}

/-- **General `m ≥ 1` Degree Bound in `V_att`:**
If all neighbors of `w₁` lie in `V_att_V ∪ L1_prev` (where `L1_prev.card ≤ m - 1`)
and `V_att_V.card ≤ N_w1.card`, then `V_att_V.card ≤ (N_w1 ∩ V_att_V).card + (m - 1)`. -/
theorem w1_isolated_deg_bound_in_Vatt [DecidableEq V] {m : ℕ}
    {N_w1 V_att_V L1_prev : Finset V}
    (hsub : N_w1 ⊆ V_att_V ∪ L1_prev)
    (hL1_card : L1_prev.card ≤ m - 1)
    (hdeg : V_att_V.card ≤ N_w1.card) :
    V_att_V.card ≤ (N_w1 ∩ V_att_V).card + (m - 1) := by
  have hpart : N_w1.card ≤ (N_w1 ∩ V_att_V).card + (N_w1 ∩ L1_prev).card := by
    have hunion : N_w1 ⊆ (N_w1 ∩ V_att_V) ∪ (N_w1 ∩ L1_prev) := by
      intro x hx
      rcases Finset.mem_union.mp (hsub hx) with hV | hL
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hV⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hL⟩)
    exact le_trans (Finset.card_le_card hunion) (Finset.card_union_le _ _)
  have hle_L1 : (N_w1 ∩ L1_prev).card ≤ L1_prev.card :=
    Finset.card_le_card Finset.inter_subset_right
  omega

/-- **`|L₁| = 1` Case:** If `N_w1 ⊆ V_att_V` and `V_att_V.card ≤ N_w1.card`,
then **`N_w1 = V_att_V`** (`w₁` is complete to `V_att_V`)! -/
theorem len1_isolated_complete_to_Vatt [DecidableEq V]
    {N_w1 V_att_V : Finset V}
    (hsub : N_w1 ⊆ V_att_V)
    (hdeg : V_att_V.card ≤ N_w1.card) :
    N_w1 = V_att_V :=
  Finset.eq_of_subset_of_card_le hsub hdeg

/-- **`|L₁| = 2` Case:** If `N_w1 ⊆ insert u₁ V_att_V` and `V_att_V.card ≤ N_w1.card`,
then **`(V_att_V \ N_w1).card ≤ 1`** (at most one non-neighbor of `w₁` in `V_att_V`)! -/
theorem len2_isolated_at_most_one_non_nbr_in_Vatt [DecidableEq V]
    {u1 : V} {N_w1 V_att_V : Finset V}
    (hsub : N_w1 ⊆ V_att_V ∪ {u1})
    (hdeg : V_att_V.card ≤ N_w1.card) :
    (V_att_V \ N_w1).card ≤ 1 := by
  have hb := w1_isolated_deg_bound_in_Vatt (m := 2) hsub (by simp) hdeg
  have hsd := Finset.card_sdiff_add_card_inter V_att_V N_w1
  rw [Finset.inter_comm] at hsd
  omega

/-- **Inner-Vertex Isolation Wrapper (`3 ≤ m`):**
Under `BJSegClique` hypotheses, any inner vertex `cyc p` (`2 ≤ p < m`) is non-adjacent
to both `W \ {w₁}` and `⋃_{j≥2} Lⱼ \ W`. -/
theorem inner_nbrs_disjoint_other_L_and_W [DecidableEq V] {G : SimpleGraph V} {L m : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 3 ≤ m) (hm_lt : m + 1 < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨m + 1, hm_lt⟩))
    (hnone : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ m → ¬ G.Adj h (cyc k))
    (hw1_no_other_U : ∀ q ∈ V_att, q ≠ ⟨0, by omega⟩ →
      ¬ G.Adj (cyc ⟨m, by omega⟩) (cyc (cSucc q)))
    {p : ℕ} (hp2 : 2 ≤ p) (hpm : p < m) :
    (∀ q ∈ V_att, q ≠ ⟨m + 1, hm_lt⟩ → ¬ G.Adj (cyc ⟨p, by omega⟩) (cyc (cPred q))) ∧
    (∀ {yv : ℕ}, m + 1 < yv → (hyv_lt : yv + 1 < L) →
      ¬ G.Adj h (cyc ⟨yv, by omega⟩) → ¬ G.Adj h (cyc ⟨yv + 1, hyv_lt⟩) →
      ¬ G.Adj (cyc ⟨p, by omega⟩) (cyc ⟨yv, by omega⟩)) := by
  obtain ⟨_, hW, hL⟩ := seg_is_clique_and_inner_isolated hmax hh_out hm_ge hm_lt
    V_att hV_att halpha hv1 hv2 hnone hw1_no_other_U
  exact ⟨hW hp2 hpm, fun hy_gt hy_lt hy_not hy1_not => hL hp2 hpm hy_gt hy_lt hy_not hy1_not⟩

end ProofGen.Conjecture199.BJLemma8Core