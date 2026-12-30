import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1
import ProofGen.Conjecture199.Conjecture199BJLemma4_6

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Final Dichotomy `(µ)` / `(φ)` (Module #38)

100% self-contained, unconditional Lean 4 formalization of the **starting dichotomy**
of Bigalke–Jung (1979) pp. 208–210 (`c199_w13_bj_satz3_report.md` §4.1):

Let `U_star := {u ∈ U : wj ~ u}`, `U_rem := U \ U_star`, and `P_star` be the successor set
of `U_star` (`P_star.card = U_star.card`, disjoint from `U_rem`, `h`, `wj`).
Then **`S := insert h (insert wj (U_rem ∪ P_star))`** has cardinality **`U.card + 2`**.
Under `α(G) ≤ U.card + 1`, `S` **cannot** be independent!

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`bj_final_dichotomy`:**
   At least one of the three edges exists:
   - `(a)` `∃ p ∈ P_star, G.Adj wj p` (`wj` hits `P*`, exception edge),
   - `(b)` `∃ p ∈ P_star, ∃ u ∈ U \ U_star, G.Adj p u` (**Case `(µ)`**),
   - `(c)` `∃ p₁ ∈ P_star, ∃ p₂ ∈ P_star, p₁ ≠ p₂ ∧ G.Adj p₁ p₂` (internal `P*` edge).
2. **`bj_final_dichotomy_non_excep`:**
   If `∀ p ∈ P_star, ¬ G.Adj wj p` (`wj` is non-exception), then **`(b)` or `(c)`** holds!
3. **`bj_final_dichotomy_of_longest_cycle`:**
   Connected directly to `IsLongestCycle G L cyc` and `indep_insert_h_U` (discharging
   `h` non-adjacent to `U_rem` and `U_rem` independent automatically!).

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJFinalDichotomy

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJLemma4_6

variable {V : Type*}

/-- **Bigalke–Jung (1979) Final Dichotomy (Abstract Form):**
Under `α(G) ≤ U.card + 1`, the `(U.card + 2)`-set `insert h (insert wj ((U \ U_star) ∪ P_star))`
contains an edge between `wj` and `P_star`, between `P_star` and `U \ U_star`, or inside `P_star`. -/
theorem bj_final_dichotomy [DecidableEq V] {G : SimpleGraph V}
    {U U_star P_star : Finset V} {h wj : V}
    (hU_sub : U_star ⊆ U)
    (hP_card : P_star.card = U_star.card)
    (hdisj_UP : Disjoint (U \ U_star) P_star)
    (hh_not : h ∉ (U \ U_star) ∪ P_star)
    (hwj_not : wj ∉ (U \ U_star) ∪ P_star)
    (hne_hw : h ≠ wj)
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ U.card + 1)
    (hU_rem_ind : G.IsIndepSet ((U \ U_star : Finset V) : Set V))
    (hh_no_U_rem : ∀ u ∈ U \ U_star, ¬ G.Adj h u)
    (hh_no_P : ∀ p ∈ P_star, ¬ G.Adj h p)
    (hh_no_wj : ¬ G.Adj h wj)
    (hwj_no_U_rem : ∀ u ∈ U \ U_star, ¬ G.Adj wj u) :
    (∃ p ∈ P_star, G.Adj wj p) ∨
    (∃ p ∈ P_star, ∃ u ∈ U \ U_star, G.Adj p u) ∨
    (∃ p₁ ∈ P_star, ∃ p₂ ∈ P_star, p₁ ≠ p₂ ∧ G.Adj p₁ p₂) := by
  by_contra hnone
  push_neg at hnone
  obtain ⟨hno_wp, hno_pu, hno_pp⟩ := hnone
  let S : Finset V := insert h (insert wj ((U \ U_star) ∪ P_star))
  have hS_ind : G.IsIndepSet (S : Set V) := by
    intro a ha b hb hne hadj
    rcases Finset.mem_insert.mp ha with rfl | ha1
    · rcases Finset.mem_insert.mp hb with rfl | hb1
      · exact hne rfl
      · rcases Finset.mem_insert.mp hb1 with rfl | hb2
        · exact hh_no_wj hadj
        · rcases Finset.mem_union.mp hb2 with hbU | hbP
          · exact hh_no_U_rem b hbU hadj
          · exact hh_no_P b hbP hadj
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2
      · rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact hh_no_wj hadj.symm
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact hne rfl
          · rcases Finset.mem_union.mp hb2 with hbU | hbP
            · exact hwj_no_U_rem b hbU hadj
            · exact hno_wp b hbP hadj
      · rcases Finset.mem_insert.mp hb with rfl | hb1
        · rcases Finset.mem_union.mp ha2 with haU | haP
          · exact hh_no_U_rem a haU hadj.symm
          · exact hh_no_P a haP hadj.symm
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · rcases Finset.mem_union.mp ha2 with haU | haP
            · exact hwj_no_U_rem a haU hadj.symm
            · exact hno_wp a haP hadj.symm
          · rcases Finset.mem_union.mp ha2 with haU | haP
            · rcases Finset.mem_union.mp hb2 with hbU | hbP
              · exact hU_rem_ind haU hbU hne hadj
              · exact hno_pu b hbP a haU hadj.symm
            · rcases Finset.mem_union.mp hb2 with hbU | hbP
              · exact hno_pu a haP b hbU hadj
              · exact hno_pp a haP b hbP hne hadj
  have hS_card : S.card = U.card + 2 := by
    have hh_not' : h ∉ insert wj ((U \ U_star) ∪ P_star) := by
      intro hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hne_hw rfl
      · exact hh_not hm'
    rw [Finset.card_insert_of_notMem hh_not', Finset.card_insert_of_notMem hwj_not,
        Finset.card_union_of_disjoint hdisj_UP, hP_card]
    have hsd := Finset.card_sdiff_add_card_inter U U_star
    rw [Finset.inter_eq_right.mpr hU_sub] at hsd
    omega
  have hle := halpha S hS_ind
  omega

/-- **Non-Exception Vertex Corollary (`wj` non-adjacent to `P_star`):**
Forces either Case `(µ)` (`P*` hits `U \ U*`) or an internal edge inside `P*`. -/
theorem bj_final_dichotomy_non_excep [DecidableEq V] {G : SimpleGraph V}
    {U U_star P_star : Finset V} {h wj : V}
    (hU_sub : U_star ⊆ U)
    (hP_card : P_star.card = U_star.card)
    (hdisj_UP : Disjoint (U \ U_star) P_star)
    (hh_not : h ∉ (U \ U_star) ∪ P_star)
    (hwj_not : wj ∉ (U \ U_star) ∪ P_star)
    (hne_hw : h ≠ wj)
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ U.card + 1)
    (hU_rem_ind : G.IsIndepSet ((U \ U_star : Finset V) : Set V))
    (hh_no_U_rem : ∀ u ∈ U \ U_star, ¬ G.Adj h u)
    (hh_no_P : ∀ p ∈ P_star, ¬ G.Adj h p)
    (hh_no_wj : ¬ G.Adj h wj)
    (hwj_no_U_rem : ∀ u ∈ U \ U_star, ¬ G.Adj wj u)
    (hwj_no_P : ∀ p ∈ P_star, ¬ G.Adj wj p) :
    (∃ p ∈ P_star, ∃ u ∈ U \ U_star, G.Adj p u) ∨
    (∃ p₁ ∈ P_star, ∃ p₂ ∈ P_star, p₁ ≠ p₂ ∧ G.Adj p₁ p₂) := by
  rcases bj_final_dichotomy hU_sub hP_card hdisj_UP hh_not hwj_not hne_hw halpha
    hU_rem_ind hh_no_U_rem hh_no_P hh_no_wj hwj_no_U_rem with ⟨p, hp, hadj⟩ | hbc
  · exact absurd hadj (hwj_no_P p hp)
  · exact hbc

/-- **Longest-Cycle Connected Form:**
Automatically discharges `U \ U_star` independence and `h` non-adjacency to `U \ U_star`
via `BJLemma4_6.indep_insert_h_U`! -/
theorem bj_final_dichotomy_of_longest_cycle [DecidableEq V] {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h wj : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (U_star P_star : Finset V)
    (hU_sub : U_star ⊆ V_att.image (fun k => cyc (cSucc k)))
    (hP_card : P_star.card = U_star.card)
    (hdisj_UP : Disjoint ((V_att.image (fun k => cyc (cSucc k))) \ U_star) P_star)
    (hh_notP : h ∉ P_star)
    (hwj_not : wj ∉ ((V_att.image (fun k => cyc (cSucc k))) \ U_star) ∪ P_star)
    (hne_hw : h ≠ wj)
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hh_no_P : ∀ p ∈ P_star, ¬ G.Adj h p)
    (hh_no_wj : ¬ G.Adj h wj)
    (hwj_no_U_rem : ∀ u ∈ (V_att.image (fun k => cyc (cSucc k))) \ U_star, ¬ G.Adj wj u) :
    (∃ p ∈ P_star, G.Adj wj p) ∨
    (∃ p ∈ P_star, ∃ u ∈ (V_att.image (fun k => cyc (cSucc k))) \ U_star, G.Adj p u) ∨
    (∃ p₁ ∈ P_star, ∃ p₂ ∈ P_star, p₁ ≠ p₂ ∧ G.Adj p₁ p₂) := by
  let U := V_att.image (fun k => cyc (cSucc k))
  obtain ⟨hU_ind, hU_card⟩ := indep_insert_h_U hmax hh_out V_att hV_att
  have hh_notU : h ∉ U := by
    intro hm; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm; exact hh_out _ hk
  have hU_card_eq : U.card = V_att.card := by
    rw [Finset.card_insert_of_notMem hh_notU] at hU_card; omega
  have hh_not : h ∉ (U \ U_star) ∪ P_star := by
    intro hm
    rcases Finset.mem_union.mp hm with hU' | hP'
    · exact hh_notU (Finset.mem_sdiff.mp hU').1
    · exact hh_notP hP'
  have hU_rem_ind : G.IsIndepSet ((U \ U_star : Finset V) : Set V) := by
    intro a ha b hb hne hadj
    exact hU_ind (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp ha).1)
      (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hb).1) hne hadj
  have hh_no_U_rem : ∀ u ∈ U \ U_star, ¬ G.Adj h u := by
    intro u hu hadj
    have huU := (Finset.mem_sdiff.mp hu).1
    exact hU_ind (Finset.mem_insert_self h U) (Finset.mem_insert_of_mem huU)
      (fun heq => hh_notU (heq ▸ huU)) hadj
  exact bj_final_dichotomy hU_sub hP_card hdisj_UP hh_not hwj_not hne_hw
    (by rwa [hU_card_eq]) hU_rem_ind hh_no_U_rem hh_no_P hh_no_wj hwj_no_U_rem

end ProofGen.Conjecture199.BJFinalDichotomy