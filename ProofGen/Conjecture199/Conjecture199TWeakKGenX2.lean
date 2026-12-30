import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import ProofGen.Conjecture199.Conjecture199GapEx1Tight
import ProofGen.Conjecture199.Conjecture199TWeakKGen

/-!
# WOWII Conjecture 199 — `(T-Weak-Ex1)` General `X2`, `X1(B_0)`, `t = 0`, and `r ≥ 2` Bounds

Self-contained Lean 4 formalization of the general-`κ`, general-`t` theorems from
`W27-TWeakK-GenFramework` (`c199_w27_tweakk_framework_report.md`) and
`W28-TWeakK-K3T5` (`c199_w28_tweakk_k3t5_report.md`):

1. **`X2_separator_bound` (`W20` / `W27`):**
   If `X₂` has size `|X₂| ≤ |S| - (p_Nfree + 1 - t)` — concretely, deleting `X₂ = Z ∪ {s*}`
   of size `|X₂| ≤ t + κ` isolates all `κ + 1` `D`-components and all `p_Nfree`
   `R_Nfree`-components while leaving `C₁` outside — then `ExcessLe G 1` forces
   **`p_Nfree + 1 ≤ t`** (i.e. `p_Nfree ≤ t - 1`)!
2. **`tweakK_t0_impossible_of_X2` (`W25` §5 / `W27`):**
   At `t = 0`, the `X₂` separator bound immediately yields `False` for **every `κ ≥ 1`**!
3. **`tweakK_gen_X1_B0_bound` (`W28` §3):**
   Generalized Family-A separator `X = {s*} ∪ H ∪ B₀` isolating `κ + 1` `D`-components
   and `p₀` `R_Nfree`-components (with no `B₁`-neighbor), leaving a vertex `w ∈ C₁ ∪ N ∪ B₁`
   outside, forces **`|B₁| + p₀ + 1 ≤ t`** (since `|H| + |B₀| + |B₁| = |Z| = t + κ - 1`)!
4. **`tweakK_gen_X1_corollary` (`W28` §3):**
   For **every `κ ≥ 1` and `t ≥ 1`**, if `p₀ = t - 1` and `B₁` is nonempty (`1 ≤ |B₁|`),
   then `ExcessLe G 1` yields `False`!
5. **`deg_into_blocks_ge_two_of_excess_le_one` (`W27` `r_v ≥ 2, r_z ≥ 2`):**
   Given `m` pairwise disjoint nonempty blocks separated by `S` with `m = |S| + 1`,
   if a vertex `z ∈ S` sends edges to only a subset `I : Finset (Fin m)` of blocks
   (with `|I| ≤ 1`), then deleting `S \ {z}` still leaves at least `|S| + 1` components,
   contradicting `ExcessLe G 1`! Hence **`2 ≤ |I|`** (`r_z ≥ 2` and `r_v ≥ 2` unconditionally).

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.TWeakKGenX2

open ProofGen.Conjecture199.GapEx1Tight
open ProofGen.Conjecture199.TWeakKGen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`X2_separator_bound` (`W20` / `W27`):**
For any `κ, t, p_Nfree : ℕ`, if `X₂ = insert sstar Z` (with `|Z| = t + κ - 1`)
isolates `κ + 1` `D`-components and `p_Nfree` `R_Nfree`-components while leaving
a vertex `w ∈ C₁` outside, then `ExcessLe G 1` forces **`p_Nfree + 1 ≤ t`**. -/
theorem X2_separator_bound {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {κ t pNfree : ℕ} (hκ : 1 ≤ κ)
    {sstar : V} {Z : Finset V} (hZ_card : Z.card = t + κ - 1)
    (D : Fin (κ + 1) → Finset V) (Rfree : Fin pNfree → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty) (hR_ne : ∀ j, (Rfree j).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar Z))
    (hR_disjX : ∀ j, Disjoint (Rfree j) (insert sstar Z))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hR_pair : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Rfree j₁) (Rfree j₂))
    (hDR_disj : ∀ i j, Disjoint (D i) (Rfree j))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar Z)
    (hR_closed : ∀ j, ∀ u ∈ Rfree j, ∀ v, G.Adj u v → v ∈ Rfree j ∨ v ∈ insert sstar Z)
    {w : V} (hwX : w ∉ insert sstar Z)
    (hwD : ∀ i, w ∉ D i) (hwR : ∀ j, w ∉ Rfree j) :
    pNfree + 1 ≤ t := by
  let X := insert sstar Z
  let B : Fin ((κ + 1) + pNfree) → Finset V := Fin.addCases D Rfree
  have hB_ne : ∀ k, (B k).Nonempty := by
    intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [B] using hD_ne i
    · simpa [B] using hR_ne j
  have hB_disjX : ∀ k, Disjoint (B k) X := by
    intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [B, X] using hD_disjX i
    · simpa [B, X] using hR_disjX j
  have hB_pair : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := by
    intro k₁ k₂
    refine Fin.addCases (fun i₁ => Fin.addCases (fun i₂ hne => ?_) (fun j₂ _ => ?_) k₂)
      (fun j₁ => Fin.addCases (fun i₂ _ => ?_) (fun j₂ hne => ?_) k₂) k₁
    · simpa [B] using hD_pair i₁ i₂ (fun h => hne (congrArg _ h))
    · simpa [B] using hDR_disj i₁ j₂
    · simpa [B] using (hDR_disj i₂ j₁).symm
    · simpa [B] using hR_pair j₁ j₂ (fun h => hne (congrArg _ h))
  have hB_closed : ∀ k, ∀ u ∈ B k, ∀ v, G.Adj u v → v ∈ B k ∨ v ∈ X := by
    intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [B, X] using hD_closed i
    · simpa [B, X] using hR_closed j
  have hwB : ∀ k, w ∉ B k := by
    intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [B] using hwD i
    · simpa [B] using hwR j
  have hle : (κ + 1) + pNfree ≤ X.card :=
    blocks_le_sep_of_excess_le_one hex B hB_ne hB_disjX hB_pair hB_closed hwX hwB
  have hX_le : X.card ≤ t + κ := by
    have := Finset.card_insert_le sstar Z
    dsimp only [X]
    omega
  omega

/-- **`tweakK_t0_impossible_of_X2` (`W25` §5 / `W27`):**
At `t = 0`, the `X₂` separator bound immediately yields `False` for every `κ ≥ 1`. -/
theorem tweakK_t0_impossible_of_X2 {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {κ pNfree : ℕ} (hκ : 1 ≤ κ)
    {sstar : V} {Z : Finset V} (hZ_card : Z.card = κ - 1)
    (D : Fin (κ + 1) → Finset V) (Rfree : Fin pNfree → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty) (hR_ne : ∀ j, (Rfree j).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar Z))
    (hR_disjX : ∀ j, Disjoint (Rfree j) (insert sstar Z))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hR_pair : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Rfree j₁) (Rfree j₂))
    (hDR_disj : ∀ i j, Disjoint (D i) (Rfree j))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar Z)
    (hR_closed : ∀ j, ∀ u ∈ Rfree j, ∀ v, G.Adj u v → v ∈ Rfree j ∨ v ∈ insert sstar Z)
    {w : V} (hwX : w ∉ insert sstar Z)
    (hwD : ∀ i, w ∉ D i) (hwR : ∀ j, w ∉ Rfree j) :
    False := by
  have h := X2_separator_bound (t := 0) hex hκ (by omega) D Rfree hD_ne hR_ne
    hD_disjX hR_disjX hD_pair hR_pair hDR_disj hD_closed hR_closed hwX hwD hwR
  omega

/-- **`tweakK_gen_X1_B0_bound` (`W28` §3):**
Generalized Family-A separator `X = {s*} ∪ H ∪ B₀` where `|H| + |B₀| + b1 = t + κ - 1`.
If `X` isolates `κ + 1` `D`-components and `p₀` `R_Nfree`-components (with no
`B₁`-neighbor) while leaving a vertex `w` outside, then `ExcessLe G 1` forces
**`b1 + p₀ + 1 ≤ t`**. -/
theorem tweakK_gen_X1_B0_bound {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {κ t b1 p0 : ℕ} (hκ : 1 ≤ κ)
    {sstar : V} {H B0 : Finset V} (hZ_split : H.card + B0.card + b1 = t + κ - 1)
    (D : Fin (κ + 1) → Finset V) (R0 : Fin p0 → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty) (hR_ne : ∀ j, (R0 j).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar (H ∪ B0)))
    (hR_disjX : ∀ j, Disjoint (R0 j) (insert sstar (H ∪ B0)))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hR_pair : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (R0 j₁) (R0 j₂))
    (hDR_disj : ∀ i j, Disjoint (D i) (R0 j))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar (H ∪ B0))
    (hR_closed : ∀ j, ∀ u ∈ R0 j, ∀ v, G.Adj u v → v ∈ R0 j ∨ v ∈ insert sstar (H ∪ B0))
    {w : V} (hwX : w ∉ insert sstar (H ∪ B0))
    (hwD : ∀ i, w ∉ D i) (hwR : ∀ j, w ∉ R0 j) :
    b1 + p0 + 1 ≤ t := by
  let X := insert sstar (H ∪ B0)
  let B : Fin ((κ + 1) + p0) → Finset V := Fin.addCases D R0
  have hB_ne : ∀ k, (B k).Nonempty := by
    intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [B] using hD_ne i
    · simpa [B] using hR_ne j
  have hB_disjX : ∀ k, Disjoint (B k) X := by
    intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [B, X] using hD_disjX i
    · simpa [B, X] using hR_disjX j
  have hB_pair : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := by
    intro k₁ k₂
    refine Fin.addCases (fun i₁ => Fin.addCases (fun i₂ hne => ?_) (fun j₂ _ => ?_) k₂)
      (fun j₁ => Fin.addCases (fun i₂ _ => ?_) (fun j₂ hne => ?_) k₂) k₁
    · simpa [B] using hD_pair i₁ i₂ (fun h => hne (congrArg _ h))
    · simpa [B] using hDR_disj i₁ j₂
    · simpa [B] using (hDR_disj i₂ j₁).symm
    · simpa [B] using hR_pair j₁ j₂ (fun h => hne (congrArg _ h))
  have hB_closed : ∀ k, ∀ u ∈ B k, ∀ v, G.Adj u v → v ∈ B k ∨ v ∈ X := by
    intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [B, X] using hD_closed i
    · simpa [B, X] using hR_closed j
  have hwB : ∀ k, w ∉ B k := by
    intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [B] using hwD i
    · simpa [B] using hwR j
  have hle : (κ + 1) + p0 ≤ X.card :=
    blocks_le_sep_of_excess_le_one hex B hB_ne hB_disjX hB_pair hB_closed hwX hwB
  have hX_le : X.card ≤ H.card + B0.card + 1 := by
    have h1 := Finset.card_insert_le sstar (H ∪ B0)
    have h2 := Finset.card_union_le H B0
    dsimp only [X]
    omega
  omega

/-- **`tweakK_gen_X1_corollary` (`W28` §3):**
When `p₀ = t - 1` and `b1 ≥ 1` (i.e. `B₁` nonempty and `b1_to_Nfree = 0`),
`ExcessLe G 1` yields `False` for **every `κ ≥ 1, t ≥ 1`**! -/
theorem tweakK_gen_X1_corollary {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {κ t b1 : ℕ} (hκ : 1 ≤ κ) (ht : 1 ≤ t) (hb1 : 1 ≤ b1)
    {sstar : V} {H B0 : Finset V} (hZ_split : H.card + B0.card + b1 = t + κ - 1)
    (D : Fin (κ + 1) → Finset V) (R0 : Fin (t - 1) → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty) (hR_ne : ∀ j, (R0 j).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar (H ∪ B0)))
    (hR_disjX : ∀ j, Disjoint (R0 j) (insert sstar (H ∪ B0)))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hR_pair : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (R0 j₁) (R0 j₂))
    (hDR_disj : ∀ i j, Disjoint (D i) (R0 j))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar (H ∪ B0))
    (hR_closed : ∀ j, ∀ u ∈ R0 j, ∀ v, G.Adj u v → v ∈ R0 j ∨ v ∈ insert sstar (H ∪ B0))
    {w : V} (hwX : w ∉ insert sstar (H ∪ B0))
    (hwD : ∀ i, w ∉ D i) (hwR : ∀ j, w ∉ R0 j) :
    False := by
  have h := tweakK_gen_X1_B0_bound hex hκ hZ_split D R0 hD_ne hR_ne hD_disjX hR_disjX
    hD_pair hR_pair hDR_disj hD_closed hR_closed hwX hwD hwR
  omega

/-- **`W27` Lemma (`r_v ≥ 2, r_z ≥ 2` from `ExcessLe G 1`):**
If `S` is a separator with `m = |S| + 1` pairwise disjoint nonempty closed blocks
`B₀, ..., B_{m-1}` and a vertex `z ∈ S` has edges to **at most one** block
(i.e. all blocks except possibly one `i₀` have no edge to `z`), then deleting
`S \ {z}` still leaves at least `|S| + 1` components — contradicting `ExcessLe G 1`!
Hence every vertex `z ∈ S` hits **at least 2** blocks! -/
theorem block_degree_ge_two_of_excess_le_one {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {S : Finset V} {z : V} (hzS : z ∈ S)
    (B : Fin (S.card + 1) → Finset V)
    (hB_ne : ∀ i, (B i).Nonempty)
    (hB_disjS : ∀ i, Disjoint (B i) S)
    (hB_pair : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hB_closed : ∀ i, ∀ u ∈ B i, ∀ v, G.Adj u v → v ∈ B i ∨ v ∈ S)
    (hz_le1 : ∃ i₀ : Fin (S.card + 1), ∀ i : Fin (S.card + 1), i ≠ i₀ →
      ∀ u ∈ B i, ¬ G.Adj u z) :
    False := by
  obtain ⟨i₀, hmiss⟩ := hz_le1
  let X := S.erase z
  have hX_card : X.card = S.card - 1 := Finset.card_erase_of_mem hzS
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hzS⟩
  -- Pick the `S.card` blocks different from `i₀` via `i₀.succAbove`.
  let B' : Fin S.card → Finset V := fun j => B (i₀.succAbove j)
  have hB'_ne : ∀ j, (B' j).Nonempty := fun j => hB_ne _
  have hB'_disjX : ∀ j, Disjoint (B' j) X :=
    fun j => (hB_disjS _).mono_right (Finset.erase_subset z S)
  have hB'_pair : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B' j₁) (B' j₂) :=
    fun j₁ j₂ hne => hB_pair _ _ (fun h => hne (Fin.succAbove_right_injective h))
  have hB'_closed : ∀ j, ∀ u ∈ B' j, ∀ v, G.Adj u v → v ∈ B' j ∨ v ∈ X := by
    intro j u hu v huv
    rcases hB_closed (i₀.succAbove j) u hu v huv with hvB | hvS
    · exact Or.inl hvB
    · right
      refine Finset.mem_erase.mpr ⟨?_, hvS⟩
      rintro rfl
      exact hmiss (i₀.succAbove j) (Fin.succAbove_ne i₀ j) u hu huv
  -- `z` itself lies outside `X` and outside every `B' j`!
  have hzX : z ∉ X := Finset.notMem_erase z S
  have hzB' : ∀ j, z ∉ B' j := fun j h => Finset.disjoint_left.mp (hB_disjS _) h hzS
  have hle : S.card ≤ X.card :=
    blocks_le_sep_of_excess_le_one hex B' hB'_ne hB'_disjX hB'_pair hB'_closed hzX hzB'
  omega

end ProofGen.Conjecture199.TWeakKGenX2
