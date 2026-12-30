import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1
import ProofGen.Conjecture199.Conjecture199BJLemma4
import ProofGen.Conjecture199.Conjecture199BJLemma4_6

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Segment-Clique Collapse (Module #35)

Combines our already-verified **Modules #24, #25, #26** (`BJLemma1`, `BJLemma4`, `BJLemma4_6`)
into the **unconditional Segment-Clique Collapse Theorem**:

Let `cyc : Fin L → V` be a longest cycle with `h ∉ range cyc`, consecutive attachments
`v₁ = cyc 0` and `v₂ = cyc (m + 1)` (`1 ≤ m`, `m + 1 < L`), `u₁ = cyc 1`, `w₁ = cyc m`,
`V_att = {k | h ~ cyc k}`, `U = V_att.image (cyc ∘ cSucc)`, and `α(G) ≤ |V_att| + 1`.

Suppose **`w₁` has NO edge to `U \ {u₁}`** (in particular, this holds whenever `w₁` has no
edge to `⋃_{j≥2} Lⱼ`, as in **Bigalke–Jung Lemma 8**).

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`u1_adj_w1_of_w1_no_other_U`:**
   If `2 ≤ m`, then **`G.Adj u₁ w₁`**!
   (Proof: otherwise `insert w₁ (insert h U)` is an independent set of size `|V_att| + 2`!)
2. **`seg_is_clique_of_w1_no_other_U`:**
   For **every** `m ≥ 1`, the **entire segment `L₁ = {cyc 1, …, cyc m}` is a CLIQUE**!
   (`∀ i j, 1 ≤ i ≤ m → 1 ≤ j ≤ m → i ≠ j → G.Adj (cyc i) (cyc j)`!)
3. **`seg_is_clique_and_inner_isolated`:**
   If `3 ≤ m`, then `L₁` is a clique **AND** no inner vertex `cyc p` (`2 ≤ p < m`) has
   any edge to `⋃_{j≥2} Lⱼ \ W` (`m + 1 < yv`, `yv + 1 < L`, `y, y⁺ ∉ V_att`) **nor**
   to `W \ {w₁}`!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJSegClique

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJLemma4
open ProofGen.Conjecture199.BJLemma4_6

variable {V : Type*}

/-- **`w₁` with no edge to `U \ {u₁}` forces `G.Adj u₁ w₁` (when `2 ≤ m`).** -/
theorem u1_adj_w1_of_w1_no_other_U [DecidableEq V] {G : SimpleGraph V} {L m : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 2 ≤ m) (hm_lt : m + 1 < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hnone : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ m → ¬ G.Adj h (cyc k))
    (hw1_no_other_U : ∀ q ∈ V_att, q ≠ ⟨0, by omega⟩ →
      ¬ G.Adj (cyc ⟨m, by omega⟩) (cyc (cSucc q))) :
    G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨m, by omega⟩) := by
  by_contra hnot
  let U := V_att.image (fun k => cyc (cSucc k))
  obtain ⟨hU_ind, hU_card⟩ := indep_insert_h_U hmax hh_out V_att hV_att
  let w1 := cyc ⟨m, by omega⟩
  have hw1_not : w1 ∉ insert h U := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hwU
    · exact hh_out _ heq
    · obtain ⟨q, hqV, hqeq⟩ := Finset.mem_image.mp hwU
      have hc : cSucc q = ⟨m, by omega⟩ := hmax.1.2.1 hqeq
      have hq_eq : q = ⟨m - 1, by omega⟩ := by
        have := congrArg cPred hc; rw [cPred_cSucc] at this; rw [this]
        exact Fin.ext (by
          change (m + L - 1) % L = m - 1
          rw [show m + L - 1 = (m - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)])
      exact hnone q (by rw [hq_eq]; simp; omega) (by rw [hq_eq]; simp) ((hV_att q).mp hqV)
  have hw1_no_h : ¬ G.Adj h w1 := hnone ⟨m, by omega⟩ (by simp; omega) (by simp)
  have hw1_no_U : ∀ u ∈ U, ¬ G.Adj w1 u := by
    intro u hu hadj
    obtain ⟨q, hqV, rfl⟩ := Finset.mem_image.mp hu
    by_cases hq0 : q = ⟨0, by omega⟩
    · subst hq0
      have hc : cSucc (⟨0, by omega⟩ : Fin L) = ⟨1, by omega⟩ := Fin.ext (by
        change (0 + 1) % L = 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hc] at hadj; exact hnot hadj.symm
    · exact hw1_no_other_U q hqV hq0 hadj
  have hind : G.IsIndepSet ((insert w1 (insert h U) : Finset V) : Set V) := by
    intro a ha b hb hne hadj
    rcases Finset.mem_insert.mp ha with rfl | haU
    · rcases Finset.mem_insert.mp hb with rfl | hbU
      · exact hne rfl
      · rcases Finset.mem_insert.mp hbU with rfl | hbU'
        · exact hw1_no_h hadj.symm
        · exact hw1_no_U b hbU' hadj
    · rcases Finset.mem_insert.mp hb with rfl | hbU
      · rcases Finset.mem_insert.mp haU with rfl | haU'
        · exact hw1_no_h hadj
        · exact hw1_no_U a haU' hadj.symm
      · exact hU_ind haU hbU hne hadj
  have hle := halpha (insert w1 (insert h U)) hind
  rw [Finset.card_insert_of_notMem hw1_not, hU_card] at hle
  omega

/-- **Segment-Clique Collapse Theorem (for all `m ≥ 1`):**
If `w₁` has no edge to `U \ {u₁}` and `α(G) ≤ |V_att| + 1`, then the **entire segment**
`L₁ = {cyc 1, …, cyc m}` is a **clique**! -/
theorem seg_is_clique_of_w1_no_other_U [DecidableEq V] {G : SimpleGraph V} {L m : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 1 ≤ m) (hm_lt : m + 1 < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨m + 1, hm_lt⟩))
    (hnone : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ m → ¬ G.Adj h (cyc k))
    (hw1_no_other_U : ∀ q ∈ V_att, q ≠ ⟨0, by omega⟩ →
      ¬ G.Adj (cyc ⟨m, by omega⟩) (cyc (cSucc q)))
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) (hij : i ≠ j) :
    G.Adj (cyc ⟨i, by omega⟩) (cyc ⟨j, by omega⟩) := by
  by_cases hm1 : m = 1
  · omega
  · have hm2 : 2 ≤ m := by omega
    have hu1w1 := u1_adj_w1_of_w1_no_other_U hmax hh_out hm2 hm_lt V_att hV_att halpha
      hv1 hnone hw1_no_other_U
    have hw1_all := adj_w1_of_u1_adj_w1 hmax hh_out hm2 hm_lt V_att hV_att halpha
      hv1 hv2 hnone hu1w1
    have hu1_all := adj_u1_of_u1_adj_w1 hmax hh_out hm2 hm_lt V_att hV_att halpha
      hv1 hv2 hnone hu1w1
    by_cases hi_eq1 : i = 1
    · subst hi_eq1; exact hu1_all j (by omega) hjm
    · by_cases hj_eq1 : j = 1
      · subst hj_eq1; exact (hu1_all i (by omega) him).symm
      · by_cases hi_eqm : i = m
        · subst hi_eqm; exact (hw1_all j (by omega) (by omega)).symm
        · by_cases hj_eqm : j = m
          · subst hj_eqm; exact hw1_all i (by omega) (by omega)
          · exact inner_is_clique_of_u1_adj_w1 hmax hh_out hm2 hm_lt V_att hV_att halpha
              hv1 hv2 hnone hu1w1 (by omega) (by omega) (by omega) (by omega) hij

/-- **Full Segment-Clique + Inner-Isolation Package (`3 ≤ m`):**
If `w₁` has no edge to `U \ {u₁}` and `α(G) ≤ |V_att| + 1`, then:
1. `L₁ = {cyc 1, …, cyc m}` is a clique;
2. No inner vertex `cyc p` (`2 ≤ p < m`) is adjacent to any `w ∈ W \ {w₁}`;
3. No inner vertex `cyc p` (`2 ≤ p < m`) is adjacent to any `cyc yv` (`m + 1 < yv`, `yv + 1 < L`,
   `y, y⁺ ∉ V_att`). -/
theorem seg_is_clique_and_inner_isolated [DecidableEq V] {G : SimpleGraph V} {L m : ℕ}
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
      ¬ G.Adj (cyc ⟨m, by omega⟩) (cyc (cSucc q))) :
    (∀ {i j : ℕ}, 1 ≤ i → (hi : i ≤ m) → 1 ≤ j → (hj : j ≤ m) → i ≠ j →
      G.Adj (cyc ⟨i, by omega⟩) (cyc ⟨j, by omega⟩)) ∧
    (∀ {p : ℕ}, 2 ≤ p → (hp : p < m) → ∀ q ∈ V_att, q ≠ ⟨m + 1, hm_lt⟩ →
      ¬ G.Adj (cyc ⟨p, by omega⟩) (cyc (cPred q))) ∧
    (∀ {p yv : ℕ}, 2 ≤ p → (hp : p < m) → m + 1 < yv → (hyv_lt : yv + 1 < L) →
      ¬ G.Adj h (cyc ⟨yv, by omega⟩) → ¬ G.Adj h (cyc ⟨yv + 1, hyv_lt⟩) →
      ¬ G.Adj (cyc ⟨p, by omega⟩) (cyc ⟨yv, by omega⟩)) := by
  have hm2 : 2 ≤ m := by omega
  have hu1w1 := u1_adj_w1_of_w1_no_other_U hmax hh_out hm2 hm_lt V_att hV_att halpha
    hv1 hnone hw1_no_other_U
  have hw1_all := adj_w1_of_u1_adj_w1 hmax hh_out hm2 hm_lt V_att hV_att halpha
    hv1 hv2 hnone hu1w1
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi1 him hj1 hjm hij
    exact seg_is_clique_of_w1_no_other_U hmax hh_out (by omega) hm_lt V_att hV_att halpha
      hv1 hv2 hnone hw1_no_other_U hi1 him hj1 hjm hij
  · intro p hp2 hpm q hqV hq_ne
    have hstep := no_edge_to_other_W_of_pred_adj_w1 hmax hh_out hm2 hm_lt
      (by omega : 1 ≤ p - 1) (by omega : p - 1 < m) hv1 hv2 hnone
      (hw1_all (p - 1) (by omega) (by omega)) ((hV_att q).mp hqV) hq_ne
    simpa only [show p - 1 + 1 = p by omega] using hstep
  · intro p yv hp2 hpm hyv_gt hyv_lt hy_not hy1_not
    exact no_edge_inner_to_other_L hmax hh_out hm_ge hm_lt hp2 hpm hyv_gt hyv_lt
      V_att hV_att halpha hv1 hv2 hnone hu1w1 hy_not hy1_not

end ProofGen.Conjecture199.BJSegClique