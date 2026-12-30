import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1
import ProofGen.Conjecture199.Conjecture199BJLemma4_6
import ProofGen.Conjecture199.Conjecture199BJS0S8

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) `S7` Connected to `IsLongestCycle` (Module #30)

Glues together our already-verified modules:
- `Conjecture199BJLemma1` (`IsLongestCycle`, `S0`, `S1`),
- `Conjecture199BJLemma4_6` (`indep_insert_h_U`),
- `Conjecture199BJS0S8` (`OneTough`, `cycle_len_ge_two_kappa_add_one`).

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`every_non_U_has_nbr_in_U`:**
   On a longest cycle `cyc : Fin L → V` with `h ∉ range cyc`,
   `V_att = {k | h ~ cyc k}`, `U = V_att.image (cyc ∘ cSucc)`, and `α(G) ≤ |V_att| + 1`:
   every vertex `x ∉ insert h U` that is non-adjacent to `h` has **at least one neighbor in `U`**!
2. **`every_non_U_non_V_has_nbr_in_U`:**
   In particular, every vertex `cyc k` on the cycle with `cyc k ∉ U` and `k ∉ V_att`
   has a neighbor in `U` (so `N(U) = C \ U`!).
3. **`longest_cycle_len_ge_two_r_add_one` (`S7` end-to-end):**
   Under `OneTough G`, if `V_att` is nonempty, `h ∉ range cyc`, and every neighbor of `U`
   lies in `range cyc \ U`, then **`2 * V_att.card + 1 ≤ L`**!
4. **`longest_cycle_len_ge_max_bound` (`S4` + `S7`):**
   If in addition `V_att.card * (hsize + 1) ≤ L`, then
   **`max (V_att.card * (hsize + 1)) (2 * V_att.card + 1) ≤ L`**.

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJS7

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJLemma4_6
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*}

/-- **`S7` Maximality Step:**
Under `α(G) ≤ |V_att| + 1`, every vertex `x ∉ insert h U` non-adjacent to `h`
has at least one neighbor in `U`. -/
theorem every_non_U_has_nbr_in_U [DecidableEq V] {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    {x : V} (hx_not : x ∉ insert h (V_att.image (fun k => cyc (cSucc k))))
    (hx_no_h : ¬ G.Adj h x) :
    ∃ u ∈ V_att.image (fun k => cyc (cSucc k)), G.Adj x u := by
  by_contra hno
  push_neg at hno
  let U := V_att.image (fun k => cyc (cSucc k))
  obtain ⟨hU_ind, hU_card⟩ := indep_insert_h_U hmax hh_out V_att hV_att
  have hind : G.IsIndepSet ((insert x (insert h U) : Finset V) : Set V) := by
    intro a ha b hb hne hadj
    rcases Finset.mem_insert.mp ha with rfl | haU
    · rcases Finset.mem_insert.mp hb with rfl | hbU
      · exact hne rfl
      · rcases Finset.mem_insert.mp hbU with rfl | hbU'
        · exact hx_no_h hadj.symm
        · exact hno b hbU' hadj
    · rcases Finset.mem_insert.mp hb with rfl | hbU
      · rcases Finset.mem_insert.mp haU with rfl | haU'
        · exact hx_no_h hadj
        · exact hno a haU' hadj.symm
      · exact hU_ind haU hbU hne hadj
  have hle := halpha (insert x (insert h U)) hind
  rw [Finset.card_insert_of_notMem hx_not, hU_card] at hle
  omega

/-- Specialization to vertices of the cycle `cyc k` with `k ∉ V_att` and `cyc k ∉ U`. -/
theorem every_non_U_non_V_has_nbr_in_U [DecidableEq V] {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    {k : Fin L}
    (hk_notV : k ∉ V_att)
    (hk_notU : cyc k ∉ V_att.image (fun j => cyc (cSucc j))) :
    ∃ u ∈ V_att.image (fun j => cyc (cSucc j)), G.Adj (cyc k) u := by
  have hx_not : cyc k ∉ insert h (V_att.image (fun j => cyc (cSucc j))) := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hU
    · exact hh_out k heq
    · exact hk_notU hU
  have hx_no_h : ¬ G.Adj h (cyc k) := fun hadj => hk_notV ((hV_att k).mpr hadj)
  exact every_non_U_has_nbr_in_U hmax hh_out V_att hV_att halpha hx_not hx_no_h

/-- **`S7` End-to-End on `IsLongestCycle`:**
Under `OneTough G`, if `V_att` is nonempty, `h ∉ range cyc`, and every neighbor of `U`
lies in `C \ U` (`C = range cyc`), then **`2 * V_att.card + 1 ≤ L`**! -/
theorem longest_cycle_len_ge_two_r_add_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    (htough : OneTough G)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (hV_ne : V_att.Nonempty)
    (hN_sub : ∀ u ∈ V_att.image (fun k => cyc (cSucc k)), ∀ y : V,
      G.Adj u y → y ∈ (Finset.univ.image cyc) \ (V_att.image (fun k => cyc (cSucc k)))) :
    2 * V_att.card + 1 ≤ L := by
  let C : Finset V := Finset.univ.image cyc
  let U : Finset V := V_att.image (fun k => cyc (cSucc k))
  have hUC : U ⊆ C := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨cSucc k, Finset.mem_univ _, rfl⟩
  have hC_card : C.card = L := by
    rw [Finset.card_image_of_injective Finset.univ hmax.1.2.1, Finset.card_univ, Fintype.card_fin]
  have hU_card : U.card = V_att.card :=
    Finset.card_image_of_injective V_att (fun a b hab => cSucc_injective (hmax.1.2.1 hab))
  have hh_notC : h ∉ C := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact hh_out k hk
  obtain ⟨k0, hk0⟩ := hV_ne
  have hT_ne : (C \ U).Nonempty := by
    refine ⟨cyc k0, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨k0, Finset.mem_univ _, rfl⟩, ?_⟩⟩
    intro hk0U
    obtain ⟨j, hjV, hjeq⟩ := Finset.mem_image.mp hk0U
    have hc : cSucc j = k0 := hmax.1.2.1 hjeq
    exact no_consec_attach_of_longest hmax hh_out ((hV_att j).mp hjV) (hc ▸ (hV_att k0).mp hk0)
  have hge := cycle_len_ge_two_kappa_add_one htough hUC hU_card hT_ne hh_notC hN_sub
  omega

/-- Combined `S4` + `S7` lower bound: `max (r * (hsize + 1)) (2 * r + 1) ≤ L`. -/
theorem longest_cycle_len_ge_max_bound [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L hsize : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    (htough : OneTough G)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (hV_ne : V_att.Nonempty)
    (hN_sub : ∀ u ∈ V_att.image (fun k => cyc (cSucc k)), ∀ y : V,
      G.Adj u y → y ∈ (Finset.univ.image cyc) \ (V_att.image (fun k => cyc (cSucc k))))
    (hS4 : V_att.card * (hsize + 1) ≤ L) :
    max (V_att.card * (hsize + 1)) (2 * V_att.card + 1) ≤ L :=
  max_le hS4 (longest_cycle_len_ge_two_r_add_one hmax htough hh_out V_att hV_att hV_ne hN_sub)

end ProofGen.Conjecture199.BJS7