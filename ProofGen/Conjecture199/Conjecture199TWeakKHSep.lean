import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import ProofGen.Conjecture199.Conjecture199GapEx1Tight
import ProofGen.Conjecture199.Conjecture199TWeakKGen
import ProofGen.Conjecture199.Conjecture199TWeakKGenX2

/-!
# WOWII Conjecture 199 — `(T-Weak-Ex1)` General `H`-Separator Theorem (`W29`)

Self-contained Lean 4 formalization of the general-`κ`, general-`t` `H`-separator
theorem from `W29-TWeakK-K3T5-Res` (`c199_w29_tweakk_k3t5_res_report.md`):

Let `X = {s*} ∪ H` where `|H| + β = |Z| = t + κ - 1`. Under `K_κ`, deleting `X`
isolates all `κ + 1` `D`-components and all `p_H` `R_Nfree`-components that have
no `B`-neighbor, while leaving a vertex `w ∈ C₁ ∪ N` outside. Therefore:

1. **`h_sep_bound_of_excess_le_one` (`W29` H-separator Lemma):**
   `ExcessLe G 1` forces **`β + p_H + 1 ≤ t`** (equivalently `excess ≥ 2 + p_H + β - t`).
2. **`tweakK_beta_eq_t_impossible` (Corollary, all `κ ≥ 1, t ≥ 1`):**
   If `β = t`, `ExcessLe G 1` yields **`False`** unconditionally!
   (Kills all `39/64` `β = 5` combos at `κ = 3, t = 5`, and all `β = t` for every `t`.)
3. **`tweakK_beta_eq_t_sub_one_pH_zero` (Corollary, all `κ ≥ 1, t ≥ 1`):**
   If `β = t - 1`, `ExcessLe G 1` forces **`p_H = 0`** (every `R_Nfree`-component
   must have a neighbor in `B`).
4. **`tweakK_beta_eq_t_sub_one_not_excess_zero` (Corollary, all `κ ≥ 1, t ≥ 1`):**
   If `β = t - 1`, even `ExcessLe G 0` (`1`-toughness) is impossible!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.TWeakKHSep

open ProofGen.Conjecture199.GapEx1Tight
open ProofGen.Conjecture199.TWeakKGen
open ProofGen.Conjecture199.TWeakKGenX2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`W29` `H`-Separator Lemma:**
For any `κ, t, β, p_H : ℕ` with `|H| + β = t + κ - 1`, if `X = {s*} ∪ H` isolates
`κ + 1` `D`-components and `p_H` `R`-components while leaving a vertex `w` outside,
then `ExcessLe G 1` forces **`β + p_H + 1 ≤ t`**. -/
theorem h_sep_bound_of_excess_le_one {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {κ t beta pH : ℕ} (hκ : 1 ≤ κ)
    {sstar : V} {H : Finset V} (hZ_split : H.card + beta = t + κ - 1)
    (D : Fin (κ + 1) → Finset V) (RH : Fin pH → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty) (hR_ne : ∀ j, (RH j).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar H))
    (hR_disjX : ∀ j, Disjoint (RH j) (insert sstar H))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hR_pair : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (RH j₁) (RH j₂))
    (hDR_disj : ∀ i j, Disjoint (D i) (RH j))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar H)
    (hR_closed : ∀ j, ∀ u ∈ RH j, ∀ v, G.Adj u v → v ∈ RH j ∨ v ∈ insert sstar H)
    {w : V} (hwX : w ∉ insert sstar H)
    (hwD : ∀ i, w ∉ D i) (hwR : ∀ j, w ∉ RH j) :
    beta + pH + 1 ≤ t := by
  have h := tweakK_gen_X1_B0_bound (t := t) (H := H) (B0 := ∅) (b1 := beta) (p0 := pH)
    hex hκ (by simpa using hZ_split) D RH hD_ne hR_ne
    (fun i => by simpa using hD_disjX i)
    (fun j => by simpa using hR_disjX j)
    hD_pair hR_pair hDR_disj
    (fun i => by simpa using hD_closed i)
    (fun j => by simpa using hR_closed j)
    (by simpa using hwX) hwD hwR
  exact h

/-- **Corollary 1 (`β = t` impossible for ALL `κ ≥ 1, t ≥ 1`):** -/
theorem tweakK_beta_eq_t_impossible {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {κ t pH : ℕ} (hκ : 1 ≤ κ)
    {sstar : V} {H : Finset V} (hZ_split : H.card + t = t + κ - 1)
    (D : Fin (κ + 1) → Finset V) (RH : Fin pH → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty) (hR_ne : ∀ j, (RH j).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar H))
    (hR_disjX : ∀ j, Disjoint (RH j) (insert sstar H))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hR_pair : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (RH j₁) (RH j₂))
    (hDR_disj : ∀ i j, Disjoint (D i) (RH j))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar H)
    (hR_closed : ∀ j, ∀ u ∈ RH j, ∀ v, G.Adj u v → v ∈ RH j ∨ v ∈ insert sstar H)
    {w : V} (hwX : w ∉ insert sstar H)
    (hwD : ∀ i, w ∉ D i) (hwR : ∀ j, w ∉ RH j) :
    False := by
  have h := h_sep_bound_of_excess_le_one hex hκ hZ_split D RH hD_ne hR_ne
    hD_disjX hR_disjX hD_pair hR_pair hDR_disj hD_closed hR_closed hwX hwD hwR
  omega

/-- **Corollary 2 (`β = t - 1 ⇒ p_H = 0` for ALL `κ ≥ 1, t ≥ 1`):** -/
theorem tweakK_beta_eq_t_sub_one_pH_zero {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {κ t pH : ℕ} (hκ : 1 ≤ κ) (ht : 1 ≤ t)
    {sstar : V} {H : Finset V} (hZ_split : H.card + (t - 1) = t + κ - 1)
    (D : Fin (κ + 1) → Finset V) (RH : Fin pH → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty) (hR_ne : ∀ j, (RH j).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar H))
    (hR_disjX : ∀ j, Disjoint (RH j) (insert sstar H))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hR_pair : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (RH j₁) (RH j₂))
    (hDR_disj : ∀ i j, Disjoint (D i) (RH j))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar H)
    (hR_closed : ∀ j, ∀ u ∈ RH j, ∀ v, G.Adj u v → v ∈ RH j ∨ v ∈ insert sstar H)
    {w : V} (hwX : w ∉ insert sstar H)
    (hwD : ∀ i, w ∉ D i) (hwR : ∀ j, w ∉ RH j) :
    pH = 0 := by
  have h := h_sep_bound_of_excess_le_one hex hκ hZ_split D RH hD_ne hR_ne
    hD_disjX hR_disjX hD_pair hR_pair hDR_disj hD_closed hR_closed hwX hwD hwR
  omega

/-- **Corollary 3 (`β = t - 1` contradicts `ExcessLe G 0` / `1`-toughness):** -/
theorem tweakK_beta_eq_t_sub_one_not_excess_zero {G : SimpleGraph V}
    (hex0 : ExcessLe G 0)
    {κ t : ℕ} (hκ : 1 ≤ κ) (ht : 1 ≤ t)
    {sstar : V} {H : Finset V} (hZ_split : H.card + (t - 1) = t + κ - 1)
    (D : Fin (κ + 1) → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar H))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar H)
    {w : V} (hwX : w ∉ insert sstar H) (hwD : ∀ i, w ∉ D i) :
    False := by
  have hge := card_components_ge_blocks_add_one D hD_ne hD_disjX hD_pair hD_closed hwX hwD
  have hle := hex0 (insert sstar H)
  have hX_le : (insert sstar H).card ≤ H.card + 1 := Finset.card_insert_le sstar H
  omega

end ProofGen.Conjecture199.TWeakKHSep
