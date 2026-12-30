import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import ProofGen.Conjecture199.Conjecture199GapEx1TreeBound
import ProofGen.Conjecture199.Conjecture199TWeakKBShare

/-!
# WOWII Conjecture 199 — `(T-Weak-Ex1)` Connector-Tree `B-share` & `B4-zero` (`W22` §2)

Self-contained Lean 4 formalization completing the **non-adjacent** half of `W22`'s
`B-share` lemma (`c199_w22_tweakk_report.md` §2) and combining it with Module #13
(`Conjecture199TWeakKBShare`):

1. **`connector_star_is_induced_tree`:**
   For any non-adjacent pair `v, b` (`¬ G.Adj v b`), common neighbor `w`
   (`G.Adj v w`, `G.Adj b w`), and disjoint private independent neighbor sets
   `A_v` (neighbors of `v`, no edges to `b, w`) and `A_b` (neighbors of `b`, no
   edges to `v, w`), `{v, b, w} ∪ A_v ∪ A_b` induces a **tree** of order
   `3 + A_v.card + A_b.card`!
2. **`connector_tree_bound`:**
   Under `TreeLe G (κ + 2)`, any such configuration forces **`A_v.card + A_b.card ≤ κ - 1`**!
3. **`b_share_k3_I1_nonadj_impossible` (`W22` `B-share`, `I_R = 1, ¬ v ~ b`):**
   If `2 ≤ A_v.card` and `2 ≤ A_b.card`, then `TreeLe G 5` yields `False`!
4. **`b_share_k3_r4_I2_nonadj_impossible` (`W22` `B4-zero`, `r_b = 4, I_R = 2, ¬ v ~ b`):**
   If `1 ≤ A_v.card` and `2 ≤ A_b.card`, then `TreeLe G 5` yields `False`!
5. **`b_share_k3_I1_impossible` (`W22` `B-share`, `I_R = 1` FULL — both `v ~ b` & `¬ v ~ b`!):**
   Eliminates `I_R = 1` completely under `TreeLe G 5` by combining Module #13
   (`b_share_k3_r3_I1_not_adj`) with `b_share_k3_I1_nonadj_impossible`!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.TWeakKB4Zero

open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.TWeakKBShare

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Connector-Star Induced Tree (`W22` Lemma C):**
`{v, b, w} ∪ A_v ∪ A_b` (where `v - w - b` is an induced `P_3` and `A_v, A_b`
are disjoint private leaves of `v` and `b`) induces a tree in `G`. -/
theorem connector_star_is_induced_tree {G : SimpleGraph V}
    {v b w : V} (hvw : G.Adj v w) (hbw : G.Adj b w) (hvb_no : ¬ G.Adj v b)
    {Av Ab : Finset V}
    (hv_not : v ∉ Av ∪ Ab) (hb_not : b ∉ Av ∪ Ab) (hw_not : w ∉ Av ∪ Ab)
    (hI_indep : G.IsIndepSet ((Av ∪ Ab : Finset V) : Set V))
    (hAv_v : ∀ a ∈ Av, G.Adj v a)
    (hAv_no_b : ∀ a ∈ Av, ¬ G.Adj b a)
    (hAv_no_w : ∀ a ∈ Av, ¬ G.Adj w a)
    (hAb_b : ∀ a ∈ Ab, G.Adj b a)
    (hAb_no_v : ∀ a ∈ Ab, ¬ G.Adj v a)
    (hAb_no_w : ∀ a ∈ Ab, ¬ G.Adj w a) :
    IsInducedTree G (insert v (insert b (insert w (Av ∪ Ab)))) := by
  let S := insert v (insert b (insert w (Av ∪ Ab)))
  let H := G.induce (S : Set V)
  let xv : (S : Set V) := ⟨v, by simp [S]⟩
  let xb : (S : Set V) := ⟨b, by simp [S]⟩
  let xw : (S : Set V) := ⟨w, by simp [S]⟩
  have hmem : ∀ z : (S : Set V), z = xv ∨ z = xb ∨ z = xw ∨ z.val ∈ Av ∨ z.val ∈ Ab := by
    intro ⟨u, hu⟩
    have hu' : u ∈ S := hu
    simp only [S, Finset.mem_insert, Finset.mem_union] at hu'
    rcases hu' with rfl | rfl | rfl | h1 | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))
  have hdeg1_Av : ∀ {z y₁ y₂ : (S : Set V)}, z.val ∈ Av →
      H.Adj z y₁ → H.Adj z y₂ → y₁ = y₂ := by
    intro z y₁ y₂ hz hy₁ hy₂
    have huniq : ∀ y : (S : Set V), H.Adj z y → y = xv := by
      intro y hy
      rcases hmem y with rfl | rfl | rfl | h1 | h2
      · rfl
      · exact absurd hy.symm (hAv_no_b z.val hz)
      · exact absurd hy.symm (hAv_no_w z.val hz)
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h1]) (G.ne_of_adj hy))
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h2]) (G.ne_of_adj hy))
    rw [huniq y₁ hy₁, huniq y₂ hy₂]
  have hdeg1_Ab : ∀ {z y₁ y₂ : (S : Set V)}, z.val ∈ Ab →
      H.Adj z y₁ → H.Adj z y₂ → y₁ = y₂ := by
    intro z y₁ y₂ hz hy₁ hy₂
    have huniq : ∀ y : (S : Set V), H.Adj z y → y = xb := by
      intro y hy
      rcases hmem y with rfl | rfl | rfl | h1 | h2
      · exact absurd hy.symm (hAb_no_v z.val hz)
      · rfl
      · exact absurd hy.symm (hAb_no_w z.val hz)
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h1]) (G.ne_of_adj hy))
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h2]) (G.ne_of_adj hy))
    rw [huniq y₁ hy₁, huniq y₂ hy₂]
  have hconn : H.Connected := by
    have : Nonempty (S : Set V) := ⟨xw⟩
    refine ⟨fun a b => ?_⟩
    have hto : ∀ z : (S : Set V), H.Reachable z xw := by
      intro z
      rcases hmem z with rfl | rfl | rfl | h1 | h2
      · exact (show H.Adj xv xw from hvw).reachable
      · exact (show H.Adj xb xw from hbw).reachable
      · exact SimpleGraph.Reachable.refl xw
      · exact (show H.Adj z xv from (hAv_v z.val h1).symm).reachable.trans
          (show H.Adj xv xw from hvw).reachable
      · exact (show H.Adj z xb from (hAb_b z.val h2).symm).reachable.trans
          (show H.Adj xb xw from hbw).reachable
    exact (hto a).trans (hto b).symm
  have hacyc : H.IsAcyclic := by
    intro u c hc
    -- No degree-1 vertex in `Av ∪ Ab` can lie on a cycle.
    have hcore : ∀ z ∈ c.support, z = xv ∨ z = xb ∨ z = xw := by
      intro z hz
      have hnot_deg1 : ¬ (∀ y₁ y₂ : (S : Set V), H.Adj z y₁ → H.Adj z y₂ → y₁ = y₂) := by
        intro huniq
        let c' := c.rotate z hz
        have hc' : c'.IsCycle := hc.rotate hz
        exact hc'.snd_ne_penultimate
          (huniq c'.snd c'.penultimate (c'.adj_snd hc'.not_nil) (c'.adj_penultimate hc'.not_nil).symm)
      rcases hmem z with rfl | rfl | rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd (fun y₁ y₂ hy₁ hy₂ => hdeg1_Av h1 hy₁ hy₂) hnot_deg1
      · exact absurd (fun y₁ y₂ hy₁ hy₂ => hdeg1_Ab h2 hy₁ hy₂) hnot_deg1
    -- In the 3-vertex core `{xv, xb, xw}`, `xv` and `xb` are NOT adjacent,
    -- so any cycle supported in `{xv, xb, xw}` must visit `xv` AND `xb` (length = 3)
    -- and contain the forbidden edge `xv - xb`!
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hcard_le : c.support.tail.toFinset.card ≤ ({xv, xb, xw} : Finset (S : Set V)).card := by
      apply Finset.card_le_card
      intro z hz
      simp only [List.mem_toFinset] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hcore z (List.mem_of_mem_tail hz)
    rw [List.toFinset_card_of_nodup hnd, List.length_tail, SimpleGraph.Walk.length_support] at hcard_le
    have h3 : ({xv, xb, xw} : Finset (S : Set V)).card ≤ 3 := Finset.card_le_three
    have hlen3 : c.length = 3 := by omega
    -- A 3-cycle in `{xv, xb, xw}` has 3 distinct vertices, so it hits all 3 of `xv, xb, xw`
    -- and therefore contains an edge between `xv` and `xb` — contradicting `hvb_no`!
    cases c with
    | nil => simp at hlen3
    | @cons _ y₁ _ h01 c1 =>
      cases c1 with
      | nil => simp at hlen3
      | @cons _ y₂ _ h12 c2 =>
        cases c2 with
        | nil => simp at hlen3
        | @cons _ y₃ _ h23 c3 =>
          cases c3 with
          | cons _ _ => simp at hlen3
          | nil =>
            -- Cycle is `u - y₁ - y₂ - u` (length 3, all distinct)
            have hnd' := hc.support_nodup
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd'
            have h01_ne : u ≠ y₁ := H.ne_of_adj h01
            have h12_ne : y₁ ≠ y₂ := H.ne_of_adj h12
            have h20_ne : y₂ ≠ u := H.ne_of_adj h23
            have h0_c := hcore u (by simp)
            have h1_c := hcore y₁ (by simp)
            have h2_c := hcore y₂ (by simp)
            have hvb' : ¬ H.Adj xv xb := hvb_no
            rcases h0_c with rfl | rfl | rfl <;>
              rcases h1_c with rfl | rfl | rfl <;>
              rcases h2_c with rfl | rfl | rfl <;>
              first
              | exact absurd rfl h01_ne
              | exact absurd rfl h12_ne
              | exact absurd rfl h20_ne
              | exact absurd h01 hvb'
              | exact absurd h01.symm hvb'
              | exact absurd h12 hvb'
              | exact absurd h12.symm hvb'
              | exact absurd h23 hvb'
              | exact absurd h23.symm hvb'
  exact ⟨hconn, hacyc⟩

/-- **`W22` Connector-Tree Bound (all `κ ≥ 1`):**
Under `TreeLe G (κ + 2)`, a non-adjacent pair `v, b` with a common neighbor `w`
and disjoint private independent neighbor sets `A_v, A_b` satisfies
**`A_v.card + A_b.card ≤ κ - 1`**! -/
theorem connector_tree_bound {G : SimpleGraph V} {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {v b w : V} (hvb_ne : v ≠ b) (hvw : G.Adj v w) (hbw : G.Adj b w) (hvb_no : ¬ G.Adj v b)
    {Av Ab : Finset V}
    (hdisj : Disjoint Av Ab)
    (hv_not : v ∉ Av ∪ Ab) (hb_not : b ∉ Av ∪ Ab) (hw_not : w ∉ Av ∪ Ab)
    (hI_indep : G.IsIndepSet ((Av ∪ Ab : Finset V) : Set V))
    (hAv_v : ∀ a ∈ Av, G.Adj v a) (hAv_no_b : ∀ a ∈ Av, ¬ G.Adj b a) (hAv_no_w : ∀ a ∈ Av, ¬ G.Adj w a)
    (hAb_b : ∀ a ∈ Ab, G.Adj b a) (hAb_no_v : ∀ a ∈ Ab, ¬ G.Adj v a) (hAb_no_w : ∀ a ∈ Ab, ¬ G.Adj w a) :
    Av.card + Ab.card ≤ κ - 1 := by
  have hle := htree (insert v (insert b (insert w (Av ∪ Ab))))
    (connector_star_is_induced_tree hvw hbw hvb_no hv_not hb_not hw_not hI_indep
      hAv_v hAv_no_b hAv_no_w hAb_b hAb_no_v hAb_no_w)
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  have hbw_ne : b ≠ w := G.ne_of_adj hbw
  have hcard : (insert v (insert b (insert w (Av ∪ Ab)))).card = 3 + Av.card + Ab.card := by
    rw [Finset.card_insert_of_notMem (by simp [hvb_ne, hvw_ne, hv_not]),
        Finset.card_insert_of_notMem (by simp [hbw_ne, hb_not]),
        Finset.card_insert_of_notMem hw_not,
        Finset.card_union_of_disjoint hdisj]
    omega
  omega

/-- **`W22` `B-share` (`κ = 3, I_R = 1, ¬ v ~ b` impossible):** -/
theorem b_share_k3_I1_nonadj_impossible {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {v b w : V} (hvb_ne : v ≠ b) (hvw : G.Adj v w) (hbw : G.Adj b w) (hvb_no : ¬ G.Adj v b)
    {Av Ab : Finset V}
    (hdisj : Disjoint Av Ab)
    (hv_not : v ∉ Av ∪ Ab) (hb_not : b ∉ Av ∪ Ab) (hw_not : w ∉ Av ∪ Ab)
    (hI_indep : G.IsIndepSet ((Av ∪ Ab : Finset V) : Set V))
    (hAv_v : ∀ a ∈ Av, G.Adj v a) (hAv_no_b : ∀ a ∈ Av, ¬ G.Adj b a) (hAv_no_w : ∀ a ∈ Av, ¬ G.Adj w a)
    (hAb_b : ∀ a ∈ Ab, G.Adj b a) (hAb_no_v : ∀ a ∈ Ab, ¬ G.Adj v a) (hAb_no_w : ∀ a ∈ Ab, ¬ G.Adj w a)
    (hAv_ge : 2 ≤ Av.card) (hAb_ge : 2 ≤ Ab.card) :
    False := by
  have h := connector_tree_bound (κ := 3) htree hvb_ne hvw hbw hvb_no hdisj hv_not hb_not hw_not
    hI_indep hAv_v hAv_no_b hAv_no_w hAb_b hAb_no_v hAb_no_w
  omega

/-- **`W22` `B4-zero` (`κ = 3, r_b = 4, I_R = 2, ¬ v ~ b` impossible):** -/
theorem b_share_k3_r4_I2_nonadj_impossible {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {v b w : V} (hvb_ne : v ≠ b) (hvw : G.Adj v w) (hbw : G.Adj b w) (hvb_no : ¬ G.Adj v b)
    {Av Ab : Finset V}
    (hdisj : Disjoint Av Ab)
    (hv_not : v ∉ Av ∪ Ab) (hb_not : b ∉ Av ∪ Ab) (hw_not : w ∉ Av ∪ Ab)
    (hI_indep : G.IsIndepSet ((Av ∪ Ab : Finset V) : Set V))
    (hAv_v : ∀ a ∈ Av, G.Adj v a) (hAv_no_b : ∀ a ∈ Av, ¬ G.Adj b a) (hAv_no_w : ∀ a ∈ Av, ¬ G.Adj w a)
    (hAb_b : ∀ a ∈ Ab, G.Adj b a) (hAb_no_v : ∀ a ∈ Ab, ¬ G.Adj v a) (hAb_no_w : ∀ a ∈ Ab, ¬ G.Adj w a)
    (hAv_ge : 1 ≤ Av.card) (hAb_ge : 2 ≤ Ab.card) :
    False := by
  have h := connector_tree_bound (κ := 3) htree hvb_ne hvw hbw hvb_no hdisj hv_not hb_not hw_not
    hI_indep hAv_v hAv_no_b hAv_no_w hAb_b hAb_no_v hAb_no_w
  omega

/-- **`W22` `B-share` (`κ = 3, I_R = 1` FULL — eliminates both `v ~ b` and `¬ v ~ b`!):** -/
theorem b_share_k3_I1_impossible {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {v b w : V} (hvb_ne : v ≠ b) (hvw : G.Adj v w) (hbw : G.Adj b w)
    {Av Ab : Finset V}
    (hdisj : Disjoint Av Ab)
    (hv_not : v ∉ Av ∪ Ab) (hb_not : b ∉ Av ∪ Ab) (hw_not : w ∉ Av ∪ Ab)
    (hI_indep : G.IsIndepSet ((Av ∪ Ab : Finset V) : Set V))
    (hAv_v : ∀ a ∈ Av, G.Adj v a) (hAv_no_b : ∀ a ∈ Av, ¬ G.Adj b a) (hAv_no_w : ∀ a ∈ Av, ¬ G.Adj w a)
    (hAb_b : ∀ a ∈ Ab, G.Adj b a) (hAb_no_v : ∀ a ∈ Ab, ¬ G.Adj v a) (hAb_no_w : ∀ a ∈ Ab, ¬ G.Adj w a)
    (hAv_ge : 2 ≤ Av.card) (hAb_ge : 2 ≤ Ab.card) :
    False := by
  by_cases hvb : G.Adj v b
  · exact b_share_general_adj_forbidden (κ := 3) htree hvb_ne hdisj hv_not hb_not hI_indep
      hAv_v hAv_no_b hAb_b hAb_no_v (by omega) hvb
  · exact b_share_k3_I1_nonadj_impossible htree hvb_ne hvw hbw hvb hdisj hv_not hb_not hw_not
      hI_indep hAv_v hAv_no_b hAv_no_w hAb_b hAb_no_v hAb_no_w hAv_ge hAb_ge

end ProofGen.Conjecture199.TWeakKB4Zero
