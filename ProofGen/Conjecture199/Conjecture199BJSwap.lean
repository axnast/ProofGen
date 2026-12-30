import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) `|L₁| = 1` Swap Lemma (Module #28)

100% self-contained, unconditional Lean 4 formalization of the **vertex-swap trick**
for a singleton segment `L₁ = {u₁}` (`u₁ = w₁ = cyc 1`, `v₁ = cyc 0`, `v₂ = cyc 2`):

Because `h ∉ range cyc` is adjacent to both `cyc 0` and `cyc 2`, replacing `cyc 1`
by `h` yields a **new longest cycle `swapCycle`** of the exact same length `L`,
with **`u₁ = cyc 1` now off-cycle**!

Consequences (all zero `sorry`, zero custom axioms):
1. **`swapCycle_isLongest`**: `swapCycle cyc h` is an `IsLongestCycle G L`.
2. **`u1_no_consec_neighbors_of_len1`** (`[propext, Quot.sound]`):
   `u₁` cannot be adjacent to `cyc i` and `cyc (cSucc i)` for any `2 ≤ i` with `i + 1 < L`!
3. **`u1_no_edge_between_succs_of_len1`** (`[propext, Quot.sound]`):
   If `u₁` is adjacent to distinct `cyc i` and `cyc j` with `i, j ≠ 1`, then
   `¬ G.Adj (swapCycle cyc h (cSucc i)) (swapCycle cyc h (cSucc j))`.
4. **`u1_nbrs_card_le_of_len1`**:
   If `α(G) ≤ r + 1` and `N_u1 ⊆ Fin L` consists of neighbors of `u₁` on `cyc`
   (excluding `1`), then **`N_u1.card ≤ r`**!
   (Proof: `insert u₁ ((N_u1.image cSucc).image (swapCycle cyc h))` is an independent set
   of size `N_u1.card + 1` by `S0` + `S1` applied to `swapCycle`!)
5. **`u1_nbrs_card_eq_of_len1`**:
   If in addition `r ≤ N_u1.card`, then **`N_u1.card = r`**.

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJSwap

open ProofGen.Conjecture199.BJLemma1

variable {V : Type*}

/-- Replace `cyc 1` by `h` in a cycle `cyc : Fin L → V`. -/
def swapCycle {L : ℕ} (cyc : Fin L → V) (h : V) : Fin L → V :=
  fun k => if k.val = 1 then h else cyc k

/-- **`swapCycle` preserves `IsLongestCycle`** when `|L₁| = 1` (`h ~ cyc 0` and `h ~ cyc 2`). -/
theorem swapCycle_isLongest {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hv1 : G.Adj h (cyc ⟨0, by have := hmax.1.1; omega⟩))
    (hv2 : G.Adj h (cyc ⟨2, by have := hmax.1.1; omega⟩)) :
    IsLongestCycle G L (swapCycle cyc h) := by
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  refine ⟨⟨hL, ?_, ?_⟩, hmax.2⟩
  · intro a b hab
    by_cases ha : a.val = 1 <;> by_cases hb : b.val = 1
    · exact Fin.ext (by omega)
    · simp only [swapCycle, if_pos ha, if_neg hb] at hab
      exact absurd hab.symm (hh_out b)
    · simp only [swapCycle, if_neg ha, if_pos hb] at hab
      exact absurd hab (hh_out a)
    · simp only [swapCycle, if_neg ha, if_neg hb] at hab
      exact hinj hab
  · intro k
    have hk := k.isLt
    by_cases hk0 : k.val = 0
    · have hnext : cSucc k = ⟨1, by omega⟩ := Fin.ext (by
        change (k.val + 1) % L = 1; rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext]
      simp only [swapCycle, if_neg (by omega : ¬ k.val = 1), if_pos (rfl : (1 : ℕ) = 1)]
      have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hkeq]; exact hv1.symm
    · by_cases hk1 : k.val = 1
      · have hnext : cSucc k = ⟨2, by omega⟩ := Fin.ext (by
          change (k.val + 1) % L = 2; rw [hk1, Nat.mod_eq_of_lt (by omega)])
        rw [hnext]
        simp only [swapCycle, if_pos hk1, if_neg (by omega : ¬ (2 : ℕ) = 1)]
        exact hv2
      · have hnext_ne1 : (cSucc k).val ≠ 1 := by
          intro h1
          have hval : (k.val + 1) % L = 1 := h1
          by_cases hlt : k.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · have : k.val + 1 = L := by omega
            rw [this, Nat.mod_self] at hval; omega
        simp only [swapCycle, if_neg hk1, if_neg hnext_ne1]
        exact hadj k

/-- `u₁ = cyc 1` is off the swapped cycle `swapCycle cyc h`. -/
lemma u1_not_on_swapCycle {L : ℕ} {cyc : Fin L → V} {h : V}
    (hL : 3 ≤ L) (hinj : Function.Injective cyc) (hh_out : ∀ k : Fin L, cyc k ≠ h) :
    ∀ k : Fin L, swapCycle cyc h k ≠ cyc ⟨1, by omega⟩ := by
  intro k heq
  by_cases hk1 : k.val = 1
  · simp only [swapCycle, if_pos hk1] at heq
    exact hh_out _ heq.symm
  · simp only [swapCycle, if_neg hk1] at heq
    have := congrArg Fin.val (hinj heq)
    exact hk1 this

/-- **`u₁` has no two consecutive neighbors outside `{v₁, v₂}` when `|L₁| = 1`.** -/
theorem u1_no_consec_neighbors_of_len1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hv1 : G.Adj h (cyc ⟨0, by have := hmax.1.1; omega⟩))
    (hv2 : G.Adj h (cyc ⟨2, by have := hmax.1.1; omega⟩))
    {i : Fin L} (hi_ne1 : i.val ≠ 1) (hi1_ne1 : (cSucc i).val ≠ 1)
    (hi : G.Adj (cyc ⟨1, by have := hmax.1.1; omega⟩) (cyc i))
    (hi1 : G.Adj (cyc ⟨1, by have := hmax.1.1; omega⟩) (cyc (cSucc i))) :
    False := by
  have hmaxS := swapCycle_isLongest hmax hh_out hv1 hv2
  have hout := u1_not_on_swapCycle hmax.1.1 hmax.1.2.1 hh_out
  have hsi : swapCycle cyc h i = cyc i := if_neg hi_ne1
  have hsi1 : swapCycle cyc h (cSucc i) = cyc (cSucc i) := if_neg hi1_ne1
  exact no_consec_attach_of_longest hmaxS hout (hsi.symm ▸ hi) (hsi1.symm ▸ hi1)

/-- **`S1` for `u₁` when `|L₁| = 1`:**
No edge joins the `swapCycle`-successors of any two distinct neighbors of `u₁`. -/
theorem u1_no_edge_between_succs_of_len1 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hv1 : G.Adj h (cyc ⟨0, by have := hmax.1.1; omega⟩))
    (hv2 : G.Adj h (cyc ⟨2, by have := hmax.1.1; omega⟩))
    {i j : Fin L} (hij : i ≠ j) (hi_ne1 : i.val ≠ 1) (hj_ne1 : j.val ≠ 1)
    (hi : G.Adj (cyc ⟨1, by have := hmax.1.1; omega⟩) (cyc i))
    (hj : G.Adj (cyc ⟨1, by have := hmax.1.1; omega⟩) (cyc j)) :
    ¬ G.Adj (swapCycle cyc h (cSucc i)) (swapCycle cyc h (cSucc j)) := by
  have hmaxS := swapCycle_isLongest hmax hh_out hv1 hv2
  have hout := u1_not_on_swapCycle hmax.1.1 hmax.1.2.1 hh_out
  have hsi : swapCycle cyc h i = cyc i := if_neg hi_ne1
  have hsj : swapCycle cyc h j = cyc j := if_neg hj_ne1
  exact no_edge_between_succs_of_longest hmaxS hout hij (hsi.symm ▸ hi) (hsj.symm ▸ hj)

/-- **`|N(u₁, C)| ≤ r` when `|L₁| = 1` and `α(G) ≤ r + 1`.** -/
theorem u1_nbrs_card_le_of_len1 [DecidableEq V] {G : SimpleGraph V} {L r : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hv1 : G.Adj h (cyc ⟨0, by have := hmax.1.1; omega⟩))
    (hv2 : G.Adj h (cyc ⟨2, by have := hmax.1.1; omega⟩))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ r + 1)
    (N_u1 : Finset (Fin L))
    (hN_ne1 : ∀ k ∈ N_u1, k.val ≠ 1)
    (hN_adj : ∀ k ∈ N_u1, G.Adj (cyc ⟨1, by have := hmax.1.1; omega⟩) (cyc k)) :
    N_u1.card ≤ r := by
  have hmaxS := swapCycle_isLongest hmax hh_out hv1 hv2
  have hout := u1_not_on_swapCycle hmax.1.1 hmax.1.2.1 hh_out
  let cycS := swapCycle cyc h
  let u1 := cyc ⟨1, by have := hmax.1.1; omega⟩
  let S := N_u1.image (fun k => cycS (cSucc k))
  have hS_card : S.card = N_u1.card :=
    Finset.card_image_of_injective N_u1 (fun a b hab =>
      cSucc_injective (hmaxS.1.2.1 hab))
  have hu1_notS : u1 ∉ S := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact hout (cSucc k) hk
  have hS_ind : G.IsIndepSet ((insert u1 S : Finset V) : Set V) := by
    intro x hx y hy hne hadj
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact hne rfl
      · obtain ⟨k, hkN, rfl⟩ := Finset.mem_image.mp hyS
        have hk_adj : G.Adj u1 (cycS k) := by
          dsimp only [cycS, swapCycle]; rw [if_neg (hN_ne1 k hkN)]; exact hN_adj k hkN
        exact no_consec_attach_of_longest hmaxS hout hk_adj hadj
    · rcases Finset.mem_insert.mp hy with rfl | hyS
      · obtain ⟨k, hkN, rfl⟩ := Finset.mem_image.mp hxS
        have hk_adj : G.Adj u1 (cycS k) := by
          dsimp only [cycS, swapCycle]; rw [if_neg (hN_ne1 k hkN)]; exact hN_adj k hkN
        exact no_consec_attach_of_longest hmaxS hout hk_adj hadj.symm
      · obtain ⟨i, hiN, rfl⟩ := Finset.mem_image.mp hxS
        obtain ⟨j, hjN, rfl⟩ := Finset.mem_image.mp hyS
        have hij : i ≠ j := fun heq => hne (congrArg (fun k => cycS (cSucc k)) heq)
        exact u1_no_edge_between_succs_of_len1 hmax hh_out hv1 hv2 hij
          (hN_ne1 i hiN) (hN_ne1 j hjN) (hN_adj i hiN) (hN_adj j hjN) hadj
  have hle := halpha (insert u1 S) hS_ind
  rw [Finset.card_insert_of_notMem hu1_notS, hS_card] at hle
  omega

/-- **`|N(u₁, C)| = r` when `|L₁| = 1`, `α(G) ≤ r + 1`, and `r ≤ |N(u₁, C)|`.** -/
theorem u1_nbrs_card_eq_of_len1 [DecidableEq V] {G : SimpleGraph V} {L r : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hv1 : G.Adj h (cyc ⟨0, by have := hmax.1.1; omega⟩))
    (hv2 : G.Adj h (cyc ⟨2, by have := hmax.1.1; omega⟩))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ r + 1)
    (N_u1 : Finset (Fin L))
    (hN_ne1 : ∀ k ∈ N_u1, k.val ≠ 1)
    (hN_adj : ∀ k ∈ N_u1, G.Adj (cyc ⟨1, by have := hmax.1.1; omega⟩) (cyc k))
    (hN_ge : r ≤ N_u1.card) :
    N_u1.card = r :=
  le_antisymm (u1_nbrs_card_le_of_len1 hmax hh_out hv1 hv2 halpha N_u1 hN_ne1 hN_adj) hN_ge

end ProofGen.Conjecture199.BJSwap