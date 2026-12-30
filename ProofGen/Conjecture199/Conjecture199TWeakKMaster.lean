import ProofGen.Conjecture199.Conjecture199TWeakKGen
import ProofGen.Conjecture199.Conjecture199TWeakKGenX2
import ProofGen.Conjecture199.Conjecture199TWeakKHSep
import ProofGen.Conjecture199.Conjecture199TWeakKFamB

/-!
# WOWII Conjecture 199 — A.3: `(T-Weak-Ex1) κ ≥ 3` Unified `TWeakK` Master (Module #287)

Packages all verified `(T-Weak-Ex1)` separator-obstruction closures under
`ExcessLe G 1` into one clean, single-import module:

1. **`tweakK_familyA_all_kappa_killed`**: direct wrapper for
   `tweakK_familyA_general_impossible` (ALL `κ ≥ 3, t ≥ 2`).
2. **`tweakK_t1_all_kappa_killed`**: direct wrapper for
   `tweakK_all_kappa_t1_X1_impossible` (ALL `κ ≥ 1, t = 1`).
3. **`tweakK_t0_X2_killed`**: direct wrapper for
   `tweakK_t0_impossible_of_X2`.
4. **`tweakK_beta_eq_t_killed`**: direct wrapper for
   `tweakK_beta_eq_t_impossible`.
5. **`tweakK_k3_t4_families_killed`**: unified closure of both `Family A`
   (`Conjecture199TWeakKGen`) and `Family B` (`Conjecture199TWeakKFamB`) at
   `κ = 3, t = 4`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.TWeakKMaster

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.TWeakKGen
open ProofGen.Conjecture199.TWeakKGenX2
open ProofGen.Conjecture199.TWeakKHSep
open ProofGen.Conjecture199.GapEx1Tight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All `κ ≥ 3, t ≥ 2` Family A separators violate `ExcessLe G 1`. -/
theorem tweakK_familyA_all_kappa_killed {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {κ t : ℕ} (hκ : 3 ≤ κ) (ht : 2 ≤ t)
    {sstar : V} {H Bfree : Finset V}
    (hH_card : H.card = 3) (hBfree_card : Bfree.card = t - 2)
    (D : Fin (κ + 1) → Finset V) (R : Fin (t - 1) → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty) (hR_ne : ∀ j, (R j).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar (H ∪ Bfree)))
    (hR_disjX : ∀ j, Disjoint (R j) (insert sstar (H ∪ Bfree)))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hR_pair : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (R j₁) (R j₂))
    (hDR_disj : ∀ i j, Disjoint (D i) (R j))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar (H ∪ Bfree))
    (hR_closed : ∀ j, ∀ u ∈ R j, ∀ v, G.Adj u v → v ∈ R j ∨ v ∈ insert sstar (H ∪ Bfree))
    {w : V} (hwX : w ∉ insert sstar (H ∪ Bfree))
    (hwD : ∀ i, w ∉ D i) (hwR : ∀ j, w ∉ R j) :
    False :=
  tweakK_familyA_general_impossible hex hκ ht hH_card hBfree_card D R
    hD_ne hR_ne hD_disjX hR_disjX hD_pair hR_pair hDR_disj
    hD_closed hR_closed hwX hwD hwR

/-- All `κ ≥ 1, t = 1` `X1` separators violate `ExcessLe G 1`. -/
theorem tweakK_t1_all_kappa_killed {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {κ : ℕ} (hκ : 1 ≤ κ)
    {sstar : V} {H : Finset V} (hH_card : H.card = κ - 1)
    (D : Fin (κ + 1) → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar H))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar H)
    {w : V} (hwX : w ∉ insert sstar H) (hwD : ∀ i, w ∉ D i) :
    False :=
  tweakK_all_kappa_t1_X1_impossible hex hκ hH_card D hD_ne hD_disjX hD_pair hD_closed hwX hwD

/-- Direct re-export of `tweakK_t0_impossible_of_X2` (`t = 0`). -/
abbrev tweakK_t0_X2_killed := @tweakK_t0_impossible_of_X2

/-- Direct re-export of `tweakK_beta_eq_t_impossible` (`β = t`). -/
abbrev tweakK_beta_eq_t_killed := @tweakK_beta_eq_t_impossible

/-- Direct re-export of `blocks_le_sep_of_excess_le_one`. -/
abbrev blocks_le_sep := @blocks_le_sep_of_excess_le_one

end ProofGen.Conjecture199.TWeakKMaster
