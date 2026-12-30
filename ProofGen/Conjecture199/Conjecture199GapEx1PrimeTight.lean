import ProofGen.Conjecture199.Conjecture199GapEx1TreeBound
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# WOWII Conjecture 199 — Unconditional Tight-Case `(Gap-Ex1')` Reduction & Bounds

This module formalizes our unconditional structural theorems for the **corrected**
tight-case bridge lemma **`(Gap-Ex1')`**:

> **`(Gap-Ex1')`** If `G` is connected, `n > 1`, `excess(G) ≤ 1`, **`tree(G) - 2 ≤ κ(G)`**,
> and non-traceable, then `tree(G) ≥ α(G)`.

In the tight case `|R| = m`, `|I| = m + 1` (`I` independent, `R = V \ I`),
under `δ_I ≥ κ` and `tree(G) ≤ κ + 2` (with **NO** false `tree(G_full) ≤ tree(G)`
assumption!), we prove:

1. **`p3_double_star_is_induced_tree`**:
   If `r₁, r₂` are non-adjacent, `x` is adjacent to both `r₁, r₂`, and `A₁, A₂` are
   disjoint subsets of an independent set `I` (disjoint from `{r₁, r₂, x}`) with
   `A₁` private to `r₁` and `A₂` private to `r₂`, then `{r₁, x, r₂} ∪ A₁ ∪ A₂` is
   an **induced tree** of size `3 + |A₁| + |A₂|`.
2. **`p3_symdiff_bound_of_tree_le`**:
   Under `TreeLe G (κ + 2)`, any non-adjacent pair `(r₁, r₂)` sharing a neighbor
   `x ∈ I` satisfies `|A₁| + |A₂| ≤ κ - 1` (stronger than the adjacent `≤ κ` bound!).
3. **`tight_m_le_two_kappa_sub_one`**:
   Arithmetic closure of the counting bound `κ(m - κ) ≤ (m - 1) * (κ / 2)`:
   for all `κ ≥ 1`, this forces **`m ≤ 2 * κ - 1`**!
4. **`tight_deficit_forces_chvatal_left`**:
   For all `κ ≥ 1`, `m ≤ 2 * κ - 1`, and `t` with `2 * κ - m + 1 ≤ t ≤ m - κ`,
   the deficit of `t` vertices of degree `≤ t` strictly exceeds `m - κ`:
   **`m - κ < t * (κ + 1 - t)`**!
5. **`tight_chvatal_right_vacuous`**:
   For all `κ ≥ 1`, `m ≤ 2 * κ - 1`, and `t` with `2 * t ≤ m + 1`,
   we have **`t < κ + 1`** (so Chvátal's `y_t ≤ t` condition is vacuously false!).
6. **`tight_chvatal_cond_from_deg_sum`**:
   Combined packaging: given a bipartite degree function `dR : R → ℕ` with
   `dR r ≤ κ + 1` and `∑ r, (κ + 1 - dR r) ≤ m - κ`, whenever `m ≤ 2 * κ - 1`,
   for every `t` with `1 ≤ t ≤ (m + 1) / 2`, if there exist `t` vertices in `R`
   with `dR r ≤ t`, then **`m + 2 - t ≤ κ + 1`**!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.GapEx1PrimeTight

open ProofGen.Conjecture199.GapEx1TreeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`P₃` Double-Star Induced Tree:**
If `r₁, r₂` are non-adjacent, `x` is adjacent to both `r₁` and `r₂`, and `A₁, A₂`
are disjoint subsets of an independent set `A₁ ∪ A₂ ∪ {x}` (with `r₁, r₂ ∉ A₁ ∪ A₂ ∪ {x}`),
such that `A₁` is complete to `r₁` & anticomplete to `r₂`, and `A₂` is complete to `r₂`
& anticomplete to `r₁`, then `{r₁, r₂, x} ∪ A₁ ∪ A₂` induces a tree! -/
theorem p3_double_star_is_induced_tree {G : SimpleGraph V}
    {r₁ r₂ x : V} (hr12_ne : r₁ ≠ r₂) (hr12_no : ¬ G.Adj r₁ r₂)
    (hx_r₁ : G.Adj r₁ x) (hx_r₂ : G.Adj r₂ x)
    {A₁ A₂ : Finset V}
    (hx_not : x ∉ A₁ ∪ A₂)
    (hr₁_not : r₁ ∉ A₁ ∪ A₂) (hr₂_not : r₂ ∉ A₁ ∪ A₂)
    (hI_indep : G.IsIndepSet ((insert x (A₁ ∪ A₂) : Finset V) : Set V))
    (hA₁_r₁ : ∀ a ∈ A₁, G.Adj r₁ a)
    (hA₁_no_r₂ : ∀ a ∈ A₁, ¬ G.Adj r₂ a)
    (hA₂_r₂ : ∀ a ∈ A₂, G.Adj r₂ a)
    (hA₂_no_r₁ : ∀ a ∈ A₂, ¬ G.Adj r₁ a) :
    IsInducedTree G (insert r₁ (insert r₂ (insert x (A₁ ∪ A₂)))) := by
  let S : Finset V := insert r₁ (insert r₂ (insert x (A₁ ∪ A₂)))
  let H := G.induce (S : Set V)
  let v₁ : (S : Set V) := ⟨r₁, by simp [S]⟩
  let v₂ : (S : Set V) := ⟨r₂, by simp [S]⟩
  let vx : (S : Set V) := ⟨x, by simp [S]⟩
  have hmem : ∀ z : (S : Set V), z = v₁ ∨ z = v₂ ∨ z = vx ∨ z.val ∈ A₁ ∨ z.val ∈ A₂ := by
    intro ⟨v, hv⟩
    have hv' : v ∈ S := hv
    simp only [S, Finset.mem_insert, Finset.mem_union] at hv'
    rcases hv' with rfl | rfl | rfl | h1 | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))
  have hdeg1_A₁ : ∀ {z y₁ y₂ : (S : Set V)}, z.val ∈ A₁ →
      H.Adj z y₁ → H.Adj z y₂ → y₁ = y₂ := by
    intro z y₁ y₂ hz hy₁ hy₂
    have huniq : ∀ y : (S : Set V), H.Adj z y → y = v₁ := by
      intro y hy
      rcases hmem y with rfl | rfl | rfl | h1 | h2
      · rfl
      · exact absurd hy.symm (hA₁_no_r₂ z.val hz)
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [vx]) (G.ne_of_adj hy))
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h1]) (G.ne_of_adj hy))
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h2]) (G.ne_of_adj hy))
    rw [huniq y₁ hy₁, huniq y₂ hy₂]
  have hdeg1_A₂ : ∀ {z y₁ y₂ : (S : Set V)}, z.val ∈ A₂ →
      H.Adj z y₁ → H.Adj z y₂ → y₁ = y₂ := by
    intro z y₁ y₂ hz hy₁ hy₂
    have huniq : ∀ y : (S : Set V), H.Adj z y → y = v₂ := by
      intro y hy
      rcases hmem y with rfl | rfl | rfl | h1 | h2
      · exact absurd hy.symm (hA₂_no_r₁ z.val hz)
      · rfl
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [vx]) (G.ne_of_adj hy))
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h1]) (G.ne_of_adj hy))
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h2]) (G.ne_of_adj hy))
    rw [huniq y₁ hy₁, huniq y₂ hy₂]
  have hconn : H.Connected := by
    haveI : Nonempty (S : Set V) := ⟨vx⟩
    refine ⟨fun a b => ?_⟩
    have hto : ∀ z : (S : Set V), H.Reachable z vx := by
      intro z
      rcases hmem z with rfl | rfl | rfl | h1 | h2
      · exact (show H.Adj v₁ vx from hx_r₁).reachable
      · exact (show H.Adj v₂ vx from hx_r₂).reachable
      · exact SimpleGraph.Reachable.refl vx
      · exact (show H.Adj z v₁ from (hA₁_r₁ z.val h1).symm).reachable.trans
          (show H.Adj v₁ vx from hx_r₁).reachable
      · exact (show H.Adj z v₂ from (hA₂_r₂ z.val h2).symm).reachable.trans
          (show H.Adj v₂ vx from hx_r₂).reachable
    exact (hto a).trans (hto b).symm
  have hacyc : H.IsAcyclic := by
    intro v c hc
    have hcore : ∀ w ∈ c.support, w = v₁ ∨ w = v₂ ∨ w = vx := by
      intro w hw
      have hnot_deg1 : ¬ (∀ y₁ y₂ : (S : Set V), H.Adj w y₁ → H.Adj w y₂ → y₁ = y₂) := by
        intro huniq
        let c' := c.rotate w hw
        have hc' : c'.IsCycle := hc.rotate hw
        exact hc'.snd_ne_penultimate
          (huniq c'.snd c'.penultimate (c'.adj_snd hc'.not_nil) (c'.adj_penultimate hc'.not_nil).symm)
      rcases hmem w with rfl | rfl | rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd (fun y₁ y₂ hy₁ hy₂ => hdeg1_A₁ h1 hy₁ hy₂) hnot_deg1
      · exact absurd (fun y₁ y₂ hy₁ hy₂ => hdeg1_A₂ h2 hy₁ hy₂) hnot_deg1
    -- Every vertex of `c` lies in `{v₁, v₂, vx}`, which is an independent-pair P₃ (no triangle!).
    -- Rotate `c` to start at `v₁` (or `v₂` or `vx`); since `v₁, v₂` are non-adjacent,
    -- any walk of length ≥ 3 in `{v₁, v₂, vx}` must repeat `vx`!
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hsub : c.support.tail.toFinset ⊆ ({v₁, v₂, vx} : Finset (S : Set V)) := by
      intro w hw
      simp only [List.mem_toFinset] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hcore w (List.mem_of_mem_tail hw)
    have hcard_le : c.support.tail.length ≤ 3 := by
      calc c.support.tail.length
          = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ ({v₁, v₂, vx} : Finset (S : Set V)).card := Finset.card_le_card hsub
        _ ≤ 3 := Finset.card_le_three
    rw [List.length_tail, SimpleGraph.Walk.length_support] at hcard_le
    have hlen3 : c.length = 3 := by omega
    -- A cycle of length 3 in `{v₁, v₂, vx}` forces `{v₁, v₂, vx}` to be a triangle, contradicting `¬ G.Adj r₁ r₂`!
    cases c with
    | nil => simp at hlen3
    | @cons _ w₁ _ h01 c1 =>
      cases c1 with
      | nil => simp at hlen3
      | @cons _ w₂ _ h12 c2 =>
        cases c2 with
        | nil => simp at hlen3
        | @cons _ w₃ _ h23 c3 =>
          cases c3 with
          | cons _ _ => simp at hlen3
          | nil =>
            have h0c := hcore v (by simp)
            have h1c := hcore w₁ (by simp)
            have h2c := hcore w₂ (by simp)
            rcases h0c with rfl | rfl | rfl <;>
              rcases h1c with rfl | rfl | rfl <;>
              rcases h2c with rfl | rfl | rfl
            all_goals first
              | exact H.loopless.irrefl _ h01
              | exact H.loopless.irrefl _ h12
              | exact H.loopless.irrefl _ h23
              | exact hr12_no h01
              | exact hr12_no h01.symm
              | exact hr12_no h12
              | exact hr12_no h12.symm
              | exact hr12_no h23
              | exact hr12_no h23.symm
  exact ⟨hconn, hacyc⟩

/-- **`P₃` Double-Star Bound under `TreeLe G (κ + 2)`:**
If `r₁, r₂` are non-adjacent and share a neighbor `x` in an independent set `I`,
then their disjoint private neighbor sets `A₁, A₂ ⊆ I` satisfy `A₁.card + A₂.card ≤ κ - 1`. -/
theorem p3_symdiff_bound_of_tree_le {G : SimpleGraph V} {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {r₁ r₂ x : V} (hr12_ne : r₁ ≠ r₂) (hr12_no : ¬ G.Adj r₁ r₂)
    (hx_r₁ : G.Adj r₁ x) (hx_r₂ : G.Adj r₂ x)
    {A₁ A₂ : Finset V}
    (hdisjA : Disjoint A₁ A₂)
    (hx_not : x ∉ A₁ ∪ A₂)
    (hr₁_not : r₁ ∉ A₁ ∪ A₂) (hr₂_not : r₂ ∉ A₁ ∪ A₂)
    (hI_indep : G.IsIndepSet ((insert x (A₁ ∪ A₂) : Finset V) : Set V))
    (hA₁_r₁ : ∀ a ∈ A₁, G.Adj r₁ a)
    (hA₁_no_r₂ : ∀ a ∈ A₁, ¬ G.Adj r₂ a)
    (hA₂_r₂ : ∀ a ∈ A₂, G.Adj r₂ a)
    (hA₂_no_r₁ : ∀ a ∈ A₂, ¬ G.Adj r₁ a) :
    A₁.card + A₂.card + 1 ≤ κ := by
  have hle := htree (insert r₁ (insert r₂ (insert x (A₁ ∪ A₂))))
    (p3_double_star_is_induced_tree hr12_ne hr12_no hx_r₁ hx_r₂ hx_not hr₁_not hr₂_not
      hI_indep hA₁_r₁ hA₁_no_r₂ hA₂_r₂ hA₂_no_r₁)
  have hr1_x : r₁ ≠ x := G.ne_of_adj hx_r₁
  have hr2_x : r₂ ≠ x := G.ne_of_adj hx_r₂
  have hcard : (insert r₁ (insert r₂ (insert x (A₁ ∪ A₂)))).card = 3 + A₁.card + A₂.card := by
    rw [Finset.card_insert_of_notMem (by simp [hr12_ne, hr1_x, hr₁_not]),
        Finset.card_insert_of_notMem (by simp [hr2_x, hr₂_not]),
        Finset.card_insert_of_notMem hx_not,
        Finset.card_union_of_disjoint hdisjA]
    omega
  omega

/-- **Tight-Case `m ≤ 2κ - 1` Counting Bound:**
For all `κ ≥ 1` and `m ≥ 1`, the inequality `κ * (m - κ) ≤ (m - 1) * (κ / 2)`
forces `m ≤ 2 * κ - 1`. -/
theorem tight_m_le_two_kappa_sub_one {κ m : ℕ} (hκ : 1 ≤ κ)
    (hbound : κ * (m - κ) ≤ (m - 1) * (κ / 2)) :
    m ≤ 2 * κ - 1 := by
  by_contra hgt
  have hm_ge : 2 * κ ≤ m := by omega
  have hhalf : 2 * (κ / 2) ≤ κ := Nat.mul_div_le κ 2
  have h1 : 2 * κ * (m - κ) ≤ 2 * (m - 1) * (κ / 2) := by
    calc 2 * κ * (m - κ) = 2 * (κ * (m - κ)) := Nat.mul_assoc 2 κ (m - κ)
      _ ≤ 2 * ((m - 1) * (κ / 2)) := Nat.mul_le_mul_left 2 hbound
      _ = 2 * (m - 1) * (κ / 2) := (Nat.mul_assoc 2 (m - 1) (κ / 2)).symm
  have h2 : 2 * (m - 1) * (κ / 2) ≤ (m - 1) * κ := by
    calc 2 * (m - 1) * (κ / 2) = (m - 1) * (2 * (κ / 2)) := by
            rw [Nat.mul_assoc, Nat.mul_comm (m - 1) (κ / 2), ← Nat.mul_assoc, Nat.mul_comm]
      _ ≤ (m - 1) * κ := Nat.mul_le_mul_left (m - 1) hhalf
  have h3 : 2 * (m - κ) ≤ m - 1 := by
    have hmul : κ * (2 * (m - κ)) ≤ κ * (m - 1) := by
      calc κ * (2 * (m - κ)) = 2 * κ * (m - κ) := by rw [← Nat.mul_assoc, Nat.mul_comm κ 2]
        _ ≤ (m - 1) * κ := le_trans h1 h2
        _ = κ * (m - 1) := Nat.mul_comm (m - 1) κ
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

/-- **Chvátal Bipartite Left Condition (Concave Parabola Bound):**
For all `κ ≥ 1`, `m ≤ 2 * κ - 1`, and `t` with `2 * κ - m + 1 ≤ t ≤ m - κ`,
the minimum degree deficit `t * (κ + 1 - t)` strictly exceeds `m - κ`! -/
theorem tight_deficit_forces_chvatal_left {κ m t : ℕ}
    (hκ : 1 ≤ κ) (hm : m ≤ 2 * κ - 1)
    (ht_lo : 2 * κ - m + 1 ≤ t) (ht_hi : t ≤ m - κ) :
    m - κ < t * (κ + 1 - t) := by
  have hmk_pos : 1 ≤ m - κ := by omega
  have ha_ge : 2 ≤ 2 * κ - m + 1 := by omega
  set a := 2 * κ - m + 1
  set b := m - κ
  set d := t - a
  set e := b - t
  have ht_eq : t = a + d := by omega
  have hkt_eq : κ + 1 - t = a + e := by omega
  have hmul_le : ∀ x y z : ℕ, x * (x + y + z) ≤ (x + y) * (x + z) := fun x y z => by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm y x]
    omega
  have hprod : a * b ≤ t * (κ + 1 - t) := by
    have hb_eq : b = a + d + e := by omega
    rw [hkt_eq, ht_eq, hb_eq]
    exact hmul_le a d e
  have h2mk : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha_ge
  omega

/-- **Chvátal Bipartite Right Condition is Vacuous:**
For all `κ ≥ 1`, `m ≤ 2 * κ - 1`, and `t` with `2 * t ≤ m + 1`, we have `t < κ + 1`. -/
theorem tight_chvatal_right_vacuous {κ m t : ℕ}
    (hκ : 1 ≤ κ) (hm : m ≤ 2 * κ - 1) (ht : 2 * t ≤ m + 1) :
    t < κ + 1 := by
  omega

/-- **Combined Chvátal Condition on `R` from Deficit Sum:**
If `dR : R → ℕ` satisfies `∀ r, dR r ≤ κ + 1` and `∑ r, (κ + 1 - dR r) ≤ m - κ`,
with `1 ≤ κ` and `m ≤ 2 * κ - 1`, then for any subset `S ⊆ R` of size `t` (`1 ≤ t`)
whose vertices all satisfy `dR r ≤ t`, we have **`m + 2 - t ≤ κ + 1`**! -/
theorem tight_chvatal_cond_from_deg_sum {R : Type*} [Fintype R] [DecidableEq R]
    {κ m t : ℕ} (hκ : 1 ≤ κ) (hm : m ≤ 2 * κ - 1) (ht_pos : 1 ≤ t)
    (dR : R → ℕ)
    (hdef : ∑ r : R, (κ + 1 - dR r) ≤ m - κ)
    {S : Finset R} (hScard : S.card = t)
    (hSdeg : ∀ r ∈ S, dR r ≤ t) :
    m + 2 - t ≤ κ + 1 := by
  by_contra hbad
  have ht_hi : t ≤ m - κ := by omega
  have hsum_S : t * (κ + 1 - t) ≤ ∑ r : R, (κ + 1 - dR r) := by
    calc t * (κ + 1 - t)
        = ∑ _r ∈ S, (κ + 1 - t) := by simp [hScard]
      _ ≤ ∑ r ∈ S, (κ + 1 - dR r) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          have := hSdeg r hr; omega
      _ ≤ ∑ r : R, (κ + 1 - dR r) := by
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  by_cases ht_lo : 2 * κ - m + 1 ≤ t
  · have hgt := tight_deficit_forces_chvatal_left hκ hm ht_lo ht_hi
    omega
  · have hgt_mk : m - κ < κ + 1 - t := by omega
    have hgt : m - κ < t * (κ + 1 - t) := by
      calc m - κ < κ + 1 - t := hgt_mk
        _ = 1 * (κ + 1 - t) := (Nat.one_mul _).symm
        _ ≤ t * (κ + 1 - t) := Nat.mul_le_mul_right _ ht_pos
    omega

end ProofGen.Conjecture199.GapEx1PrimeTight
