import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import ProofGen.Conjecture199.Conjecture199GapEx1Tight

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Satz 3 Framework `S0`–`S8` (Module #23)

Self-contained Lean 4 formalization of the elementary **Bigalke–Jung (1979) Satz 3**
longest-cycle structural lemmas `S2, S3, S6, S7, S8` from
`c199_w20_bj_close_report.md` §4:

Let `A` be a finite simple graph on `V` with independence bound
`AlphaLe A a := ∀ S : Finset V, A.IsIndepSet (S : Set V) → S.card ≤ a`
and 1-toughness bound
`OneTough A := ∀ S : Finset V, S.Nonempty → Nat.card (DelSub A S).ConnectedComponent ≤ S.card`.

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`bj_equality_regime` (`S2`):**
   If `U` is independent of size `m`, `h ∉ U` has no edges to `U`, `κ ≤ m`, and
   `AlphaLe A (κ + 1)`, then `insert h U` is independent of size `m + 1`, forcing
   **`m = κ`** (and **`m + 1 = κ + 1`**).
2. **`off_cycle_comp_is_clique` (`S3`):**
   Under `S2` (`U` independent of size `κ`, `H` disjoint from `U`, no edges between
   `H` and `U`, `AlphaLe A (κ + 1)`), **`H` is a clique** (`∀ h₁ h₂ ∈ H, h₁ ≠ h₂ → A.Adj h₁ h₂`).
3. **`bj_chord_exists_of_one_tough` (`S6`):**
   Under `OneTough A`, if `V_att` (`|V_att| = m`) separates `H` (nonempty) from `m`
   pairwise-disjoint nonempty sets `L_0, …, L_{m-1}` (with no edges from `H` to `L_i`
   and no edges from `L_i` to `V \ (V_att ∪ L_i)`), then **there must exist a chord**
   between two distinct segments `L_i` and `L_j` (`i ≠ j`)!
4. **`cycle_len_ge_two_kappa_add_one` (`S7`):**
   Under `OneTough A`, if `U ⊆ C` is an independent set of size `κ`, `h ∉ C` has no
   edges to `U`, and every neighbor of `U` lies inside `C \ U`, then
   **`2 * κ + 1 ≤ C.card`**!
5. **`uw_bipartite_indep_le_kappa` (`S8`):**
   If `h` has no edges to `U ∪ W` (`h ∉ U ∪ W`) and `AlphaLe A (κ + 1)`, then every
   independent set `X ⊆ U ∪ W` has **`X.card ≤ κ`** (which by König's theorem implies
   a perfect matching in the bipartite graph `A[U, W]`).

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJS0S8

open ProofGen.Conjecture199.GapEx1Tight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every independent set in `A` has cardinality at most `a`. -/
def AlphaLe (A : SimpleGraph V) (a : ℕ) : Prop :=
  ∀ S : Finset V, A.IsIndepSet (S : Set V) → S.card ≤ a

/-- 1-toughness on nonempty separators: `∀ S ≠ ∅, c(A - S) ≤ |S|`. -/
def OneTough (A : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.Nonempty → Nat.card (DelSub A S).ConnectedComponent ≤ S.card

/-- Helper: adding a vertex `h` anticomplete to an independent set `U` yields an
independent set `insert h U`. -/
lemma isIndepSet_insert_of_no_adj {A : SimpleGraph V} {U : Finset V} {h : V}
    (hU : A.IsIndepSet (U : Set V))
    (hno : ∀ u ∈ U, ¬ A.Adj h u) :
    A.IsIndepSet ((insert h U : Finset V) : Set V) := by
  intro x hx y hy hne hadj
  rcases Finset.mem_insert.mp hx with rfl | hxU
  · rcases Finset.mem_insert.mp hy with rfl | hyU
    · exact hne rfl
    · exact hno y hyU hadj
  · rcases Finset.mem_insert.mp hy with rfl | hyU
    · exact hno x hxU hadj.symm
    · exact hU hxU hyU hne hadj

/-- **`S2` (Bigalke–Jung Equality Regime):**
If `U` is independent of size `m`, `h ∉ U` has no edges to `U`, `κ ≤ m`, and
`AlphaLe A (κ + 1)`, then `m = κ` and `(insert h U).card = κ + 1`. -/
theorem bj_equality_regime {A : SimpleGraph V} {κ m : ℕ}
    (halpha : AlphaLe A (κ + 1))
    (hκ_le : κ ≤ m)
    {U : Finset V} (hU_card : U.card = m) (hU_indep : A.IsIndepSet (U : Set V))
    {h : V} (hh_notU : h ∉ U) (hno : ∀ u ∈ U, ¬ A.Adj h u) :
    m = κ ∧ (insert h U).card = κ + 1 := by
  have hind := isIndepSet_insert_of_no_adj hU_indep hno
  have hle := halpha (insert h U) hind
  have hcard : (insert h U).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hh_notU, hU_card]
  omega

/-- **`S3` (Off-Cycle Component Is a Clique):**
If `U` is independent of size `κ`, `H` is disjoint from `U` with no edges to `U`,
and `AlphaLe A (κ + 1)`, then any two distinct vertices of `H` are adjacent! -/
theorem off_cycle_comp_is_clique {A : SimpleGraph V} {κ : ℕ}
    (halpha : AlphaLe A (κ + 1))
    {U H : Finset V} (hU_card : U.card = κ) (hU_indep : A.IsIndepSet (U : Set V))
    (hdisj : Disjoint H U)
    (hno : ∀ h ∈ H, ∀ u ∈ U, ¬ A.Adj h u) :
    ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → A.Adj h₁ h₂ := by
  intro h₁ hh₁ h₂ hh₂ hne
  by_contra hnot
  have h1_ind := isIndepSet_insert_of_no_adj hU_indep (hno h₁ hh₁)
  have h2_ind : A.IsIndepSet ((insert h₂ (insert h₁ U) : Finset V) : Set V) := by
    refine isIndepSet_insert_of_no_adj h1_ind (fun x hx => ?_)
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · exact fun hadj => hnot hadj.symm
    · exact hno h₂ hh₂ x hxU
  have hle := halpha (insert h₂ (insert h₁ U)) h2_ind
  have h1_notU : h₁ ∉ U := Finset.disjoint_left.mp hdisj hh₁
  have h2_not : h₂ ∉ insert h₁ U := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | h2U
    · exact hne rfl
    · exact Finset.disjoint_left.mp hdisj hh₂ h2U
  have hcard : (insert h₂ (insert h₁ U)).card = κ + 2 := by
    rw [Finset.card_insert_of_notMem h2_not, Finset.card_insert_of_notMem h1_notU, hU_card]
  omega

/-- **`S6` (1-Toughness Forces a Chord Between Distinct Segment Interiors):**
Under `OneTough A`, if a nonempty attachment set `V_att` (`|V_att| = m`) separates
a nonempty vertex `h` from `m` pairwise-disjoint nonempty segments `L 0, …, L (m-1)`
(each having all its neighbors inside `V_att ∪ L i`), then **contradiction**! -/
theorem bj_chord_exists_of_one_tough {A : SimpleGraph V} {m : ℕ}
    (htough : OneTough A)
    {V_att : Finset V} (hV_ne : V_att.Nonempty) (hV_card : V_att.card = m)
    {L : Fin m → Finset V}
    (hL_ne : ∀ i : Fin m, (L i).Nonempty)
    (hL_disj_V : ∀ i : Fin m, Disjoint (L i) V_att)
    (hL_closed : ∀ i : Fin m, ∀ x ∈ L i, ∀ y : V, A.Adj x y → y ∈ V_att ∨ y ∈ L i)
    (hL_pair : ∀ i j : Fin m, i ≠ j → Disjoint (L i) (L j))
    {h : V} (hh_notV : h ∉ V_att) (hh_notL : ∀ i : Fin m, h ∉ L i) :
    False := by
  classical
  -- Map `Option (Fin m)` injectively into connected components of `A - V_att`!
  let pick : Fin m → V := fun i => (hL_ne i).choose
  have hpick_mem : ∀ i : Fin m, pick i ∈ L i := fun i => (hL_ne i).choose_spec
  let f : Option (Fin m) → (DelSub A V_att).ConnectedComponent := fun
    | none => (DelSub A V_att).connectedComponentMk ⟨h, hh_notV⟩
    | some i => (DelSub A V_att).connectedComponentMk
        ⟨pick i, Finset.disjoint_left.mp (hL_disj_V i) (hpick_mem i)⟩
  -- Helper: any walk in `A - V_att` starting inside `L i` stays inside `L i`!
  have hstay : ∀ (i : Fin m) {x y : {v : V // v ∈ (V_att : Set V)ᶜ}},
      (DelSub A V_att).Walk x y → x.val ∈ L i → y.val ∈ L i := by
    intro i x y w hx
    induction w with
    | nil => exact hx
    | @cons a b _ hab _ ih =>
      have hb : b.val ∈ V_att ∨ b.val ∈ L i := hL_closed i a.val hx b.val hab
      exact ih (hb.resolve_left b.property)
  have hf_inj : Function.Injective f := by
    intro o₁ o₂ heq
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some j =>
        rw [SimpleGraph.ConnectedComponent.eq] at heq
        obtain ⟨w⟩ := heq.symm
        exact absurd (hstay j w (hpick_mem j)) (hh_notL j)
    | some i =>
      cases o₂ with
      | none =>
        rw [SimpleGraph.ConnectedComponent.eq] at heq
        obtain ⟨w⟩ := heq
        exact absurd (hstay i w (hpick_mem i)) (hh_notL i)
      | some j =>
        by_cases hij : i = j
        · exact congrArg some hij
        · rw [SimpleGraph.ConnectedComponent.eq] at heq
          obtain ⟨w⟩ := heq
          have hj : pick j ∈ L i := hstay i w (hpick_mem i)
          exact absurd hj (Finset.disjoint_left.mp (hL_pair j i (Ne.symm hij)) (hpick_mem j))
  have hge : m + 1 ≤ Nat.card (DelSub A V_att).ConnectedComponent := by
    have h1 := Nat.card_le_card_of_injective f hf_inj
    have h2 : Nat.card (Option (Fin m)) = m + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    omega
  have hle := htough V_att hV_ne
  omega

/-- **`S7` (Cycle Length Lower Bound `|Cyc| ≥ 2κ + 1`):**
Under `OneTough A`, if `U ⊆ C` is an independent set of size `κ ≥ 1`, `h ∉ C`
has no edges to `U`, and every neighbor of `U` lies inside `T := C \ U`, then
`2 * κ + 1 ≤ C.card`! -/
theorem cycle_len_ge_two_kappa_add_one {A : SimpleGraph V} {κ : ℕ}
    (htough : OneTough A)
    {C U : Finset V} (hUC : U ⊆ C) (hU_card : U.card = κ)
    (hT_ne : (C \ U).Nonempty)
    {h : V} (hh_notC : h ∉ C)
    (hN_sub : ∀ u ∈ U, ∀ y : V, A.Adj u y → y ∈ C \ U) :
    2 * κ + 1 ≤ C.card := by
  let T : Finset V := C \ U
  have hdisj : Disjoint U T := Finset.disjoint_sdiff
  have hh_notT : h ∉ T := fun ht => hh_notC (Finset.mem_sdiff.mp ht).1
  have hh_notU : h ∉ U := fun hu => hh_notC (hUC hu)
  have hge : U.card + 1 ≤ Nat.card (DelSub A T).ConnectedComponent :=
    card_components_ge_add_one hdisj hN_sub hh_notT hh_notU
  have hT_card : T.card = C.card - κ := by
    have := Finset.card_sdiff_add_card_inter C U
    rw [Finset.inter_eq_right.mpr hUC, hU_card] at this
    change (C \ U).card = C.card - κ
    omega
  have hle := htough T hT_ne
  omega

/-- **`S8` (`U ∪ W` Independent Set Bound):**
If `h ∉ U ∪ W` has no edges to `U ∪ W` and `AlphaLe A (κ + 1)`, then every
independent set `X ⊆ U ∪ W` satisfies **`X.card ≤ κ`**.
(Combined with König's theorem, this forces a perfect matching in `A[U, W]`!) -/
theorem uw_bipartite_indep_le_kappa {A : SimpleGraph V} {κ : ℕ}
    (halpha : AlphaLe A (κ + 1))
    {U W X : Finset V} (hX_sub : X ⊆ U ∪ W)
    (hX_indep : A.IsIndepSet (X : Set V))
    {h : V} (hh_not : h ∉ U ∪ W)
    (hno : ∀ v ∈ U ∪ W, ¬ A.Adj h v) :
    X.card ≤ κ := by
  have hind := isIndepSet_insert_of_no_adj hX_indep (fun u hu => hno u (hX_sub hu))
  have hle := halpha (insert h X) hind
  have hh_notX : h ∉ X := fun hx => hh_not (hX_sub hx)
  rw [Finset.card_insert_of_notMem hh_notX] at hle
  omega

end ProofGen.Conjecture199.BJS0S8
