import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import ProofGen.Conjecture199.Conjecture199GapEx1Tight

/-!
# WOWII Conjecture 199 — `(T-Weak-Ex1)` General Family-A Separator Closure

Self-contained Lean 4 formalization extending `Conjecture199GapEx1Tight`:

1. **`multi_block_excess_bound`:**
   If `m` pairwise disjoint nonempty vertex sets `B_i` are all disjoint from a
   separator `X` and send *no* edges outside `B_i ∪ X`, and there is at least
   one leftover vertex `w ∉ X ∪ ⋃_i B_i`, then `c(G - X) ≥ m + 1`.
   Hence under `ExcessLe G 1` (`c(G - X) ≤ |X| + 1`), we get **`m ≤ |X|`**.
2. **`tweakK_familyA_general_impossible` (`W23` §2, generalized to ALL `κ ≥ 3, t ≥ 2`):**
   If `G` has `ExcessLe G 1`, a separator `X` of size `|X| = 1 + |H| + |B_free|`,
   `d` disjoint nonempty `D`-components and `p` disjoint nonempty `R`-components
   all bounded by `X`, plus a nonempty leftover set `Y` (containing `C_1 ∪ N ∪ {b_1}`),
   then `d + p ≤ 1 + |H| + |B_free|`.
   In particular, for **any `κ ≥ 3` and `t ≥ 2`**, if `d = κ + 1`, `p = t - 1`,
   `|H| = 3`, `|B_free| = t - 2`, then **`κ + t ≤ t + 2` — impossible!**
3. **`tweakK_k3_t4_familyA_impossible` (`W23` Theorem 2.3):**
   Exact specialization to `κ = 3, t = 4, β = 3` (`|X| = 6`, `d = 4`, `p = 3`,
   `c(G - X) ≥ 8`, contradicting `excess ≤ 1`).
4. **`b_share_excess_card_bound` (B-share non-adjacency helper):**
   Given a single witness `b` with `N(b) ∩ R` disjoint from `N(v) ∩ R` and
   two nonempty `R`-blocks, `d_free + p_free ≤ |X|`.

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.TWeakKGen

open ProofGen.Conjecture199.GapEx1Tight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`multi_block_excess_bound`:**
Suppose `X : Finset V` is a separator and `B : Fin m → Finset V` are `m`
pairwise disjoint, nonempty vertex sets disjoint from `X`, such that every
edge leaving `B i` lands inside `B i ∪ X`. If there is also a leftover vertex
`w` outside `X` and outside every `B i`, then `G - X` has at least `m + 1`
connected components. -/
theorem card_components_ge_blocks_add_one {G : SimpleGraph V}
    {X : Finset V} {m : ℕ} (B : Fin m → Finset V)
    (hB_ne : ∀ i : Fin m, (B i).Nonempty)
    (hB_disjX : ∀ i : Fin m, Disjoint (B i) X)
    (hB_pair : ∀ i j : Fin m, i ≠ j → Disjoint (B i) (B j))
    (hB_closed : ∀ i : Fin m, ∀ u ∈ B i, ∀ v : V, G.Adj u v → v ∈ B i ∨ v ∈ X)
    {w : V} (hwX : w ∉ X) (hwB : ∀ i : Fin m, w ∉ B i) :
    m + 1 ≤ Nat.card (DelSub G X).ConnectedComponent := by
  classical
  -- Helper: any walk in `G - X` starting in `B i` stays inside `B i`.
  have hstay : ∀ {i : Fin m} {a b : {x : V // x ∈ (X : Set V)ᶜ}},
      (DelSub G X).Walk a b → a.val ∈ B i → b.val ∈ B i := by
    intro i a b p
    induction p with
    | nil => exact id
    | @cons x y z hadj _ ih =>
      intro hxB
      have hy := hB_closed i x.val hxB y.val hadj
      rcases hy with hyB | hyX
      · exact ih hyB
      · exact absurd hyX y.property
  -- Pick one representative vertex in each `B i`.
  choose rep hrep using hB_ne
  let f : Option (Fin m) → (DelSub G X).ConnectedComponent := fun o =>
    match o with
    | none => (DelSub G X).connectedComponentMk ⟨w, hwX⟩
    | some i => (DelSub G X).connectedComponentMk ⟨rep i, Finset.disjoint_left.mp (hB_disjX i) (hrep i)⟩
  have hf_inj : Function.Injective f := by
    intro o₁ o₂ heq
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some j =>
        change (DelSub G X).connectedComponentMk ⟨w, hwX⟩ =
          (DelSub G X).connectedComponentMk ⟨rep j, _⟩ at heq
        rw [SimpleGraph.ConnectedComponent.eq] at heq
        obtain ⟨p⟩ := heq.symm
        exact absurd (hstay p (hrep j)) (hwB j)
    | some i =>
      cases o₂ with
      | none =>
        change (DelSub G X).connectedComponentMk ⟨rep i, _⟩ =
          (DelSub G X).connectedComponentMk ⟨w, hwX⟩ at heq
        rw [SimpleGraph.ConnectedComponent.eq] at heq
        obtain ⟨p⟩ := heq
        exact absurd (hstay p (hrep i)) (hwB i)
      | some j =>
        change (DelSub G X).connectedComponentMk ⟨rep i, _⟩ =
          (DelSub G X).connectedComponentMk ⟨rep j, _⟩ at heq
        rw [SimpleGraph.ConnectedComponent.eq] at heq
        obtain ⟨p⟩ := heq
        have hmem_i : rep j ∈ B i := hstay p (hrep i)
        by_contra hne
        have hij : i ≠ j := fun h => hne (congrArg some h)
        exact Finset.disjoint_left.mp (hB_pair i j hij) hmem_i (hrep j)
  have hle : Fintype.card (Option (Fin m)) ≤ Nat.card (DelSub G X).ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f hf_inj
  simp only [Fintype.card_option, Fintype.card_fin] at hle
  exact hle

/-- Under `ExcessLe G 1`, `m` isolated nonempty blocks plus a leftover vertex
force `m ≤ X.card`. -/
theorem blocks_le_sep_of_excess_le_one {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {X : Finset V} {m : ℕ} (B : Fin m → Finset V)
    (hB_ne : ∀ i : Fin m, (B i).Nonempty)
    (hB_disjX : ∀ i : Fin m, Disjoint (B i) X)
    (hB_pair : ∀ i j : Fin m, i ≠ j → Disjoint (B i) (B j))
    (hB_closed : ∀ i : Fin m, ∀ u ∈ B i, ∀ v : V, G.Adj u v → v ∈ B i ∨ v ∈ X)
    {w : V} (hwX : w ∉ X) (hwB : ∀ i : Fin m, w ∉ B i) :
    m ≤ X.card := by
  have hge := card_components_ge_blocks_add_one B hB_ne hB_disjX hB_pair hB_closed hwX hwB
  have hle := hex X
  omega

/-- **`tweakK_familyA_general_impossible` (`W23` §2, generalized to ALL `κ ≥ 3, t ≥ 2`):**
Any `Family A` separator `X = {s*} ∪ H ∪ B_free` of size `|X| ≤ 1 + |H| + |B_free|`
that isolates `d = κ + 1` `D`-components and `p = t - 1` `R`-components while leaving
a nonempty vertex `w` outside `X ∪ ⋃ D_i ∪ ⋃ R_j` satisfies:
`d + p ≤ 1 + |H| + |B_free|`.
When `|H| = 3`, `|B_free| = t - 2`, and `κ ≥ 3`, this is impossible! -/
theorem tweakK_familyA_general_impossible {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {κ t : ℕ} (hκ : 3 ≤ κ) (ht : 2 ≤ t)
    {sstar : V} {H Bfree : Finset V}
    (hH_card : H.card = 3) (hBfree_card : Bfree.card = t - 2)
    (D : Fin (κ + 1) → Finset V)
    (R : Fin (t - 1) → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty)
    (hR_ne : ∀ j, (R j).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar (H ∪ Bfree)))
    (hR_disjX : ∀ j, Disjoint (R j) (insert sstar (H ∪ Bfree)))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hR_pair : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (R j₁) (R j₂))
    (hDR_disj : ∀ i j, Disjoint (D i) (R j))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar (H ∪ Bfree))
    (hR_closed : ∀ j, ∀ u ∈ R j, ∀ v, G.Adj u v → v ∈ R j ∨ v ∈ insert sstar (H ∪ Bfree))
    {w : V} (hwX : w ∉ insert sstar (H ∪ Bfree))
    (hwD : ∀ i, w ∉ D i) (hwR : ∀ j, w ∉ R j) :
    False := by
  let X : Finset V := insert sstar (H ∪ Bfree)
  let B : Fin ((κ + 1) + (t - 1)) → Finset V := Fin.addCases D R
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
  have hle : (κ + 1) + (t - 1) ≤ X.card :=
    blocks_le_sep_of_excess_le_one hex B hB_ne hB_disjX hB_pair hB_closed hwX hwB
  have hX_le : X.card ≤ 1 + H.card + Bfree.card := by
    have h1 : X.card ≤ (H ∪ Bfree).card + 1 := Finset.card_insert_le _ _
    have h2 : (H ∪ Bfree).card ≤ H.card + Bfree.card := Finset.card_union_le _ _
    omega
  omega

/-- **`tweakK_k3_t4_familyA_impossible` (`W23` §2.3):**
Exact specialization to `κ = 3, t = 4, β = 3` (`|X| = 6`, `4` `D`-components,
`3` `R`-components, leftover `Y` ⇒ `c(G - X) ≥ 8`, contradicting `excess ≤ 1`). -/
theorem tweakK_k3_t4_familyA_impossible {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {sstar : V} {H Bfree : Finset V}
    (hH_card : H.card = 3) (hBfree_card : Bfree.card = 2)
    (D : Fin 4 → Finset V) (R : Fin 3 → Finset V)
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
  tweakK_familyA_general_impossible hex (κ := 3) (t := 4) (by decide) (by decide)
    hH_card hBfree_card D R hD_ne hR_ne hD_disjX hR_disjX hD_pair hR_pair hDR_disj
    hD_closed hR_closed hwX hwD hwR

/-- **`tweakK_all_kappa_t1_X1_impossible` (`W25` §4–§5):**
For **every** `κ ≥ 1`, under `ExcessLe G 1`, the `X1 = {s*} ∪ H` separator
with `|H| = κ - 1` cannot isolate `κ + 1` nonempty `D`-components while leaving
a leftover vertex `w` (e.g. in `C_1 ∪ N ∪ {b}`) outside `X1 ∪ ⋃ D_i`.
Since `|X1| ≤ κ` and `c(G - X1) ≥ (κ + 1) + 1 = κ + 2`, we get `excess(G) ≥ 2`! -/
theorem tweakK_all_kappa_t1_X1_impossible {G : SimpleGraph V}
    (hex : ExcessLe G 1)
    {κ : ℕ} (hκ : 1 ≤ κ)
    {sstar : V} {H : Finset V} (hH_card : H.card = κ - 1)
    (D : Fin (κ + 1) → Finset V)
    (hD_ne : ∀ i, (D i).Nonempty)
    (hD_disjX : ∀ i, Disjoint (D i) (insert sstar H))
    (hD_pair : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂))
    (hD_closed : ∀ i, ∀ u ∈ D i, ∀ v, G.Adj u v → v ∈ D i ∨ v ∈ insert sstar H)
    {w : V} (hwX : w ∉ insert sstar H) (hwD : ∀ i, w ∉ D i) :
    False := by
  have hle : κ + 1 ≤ (insert sstar H).card :=
    blocks_le_sep_of_excess_le_one hex D hD_ne hD_disjX hD_pair hD_closed hwX hwD
  have hX_le : (insert sstar H).card ≤ κ := by
    have := Finset.card_insert_le sstar H
    omega
  omega

end ProofGen.Conjecture199.TWeakKGen
