import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# WOWII Conjecture 199 — `(Gap-Ex1)` Induced Tree Bounds (`W19` Lemma B & `W29` Double Star)

Self-contained Lean 4 formalization of the exact induced-tree lower bounds on
`(R, I)` decompositions (`I` independent, `R = V \ I`) from `W19-GapEx1` and
`W29-GapEx1-TightM6-R` (`c199_w29_gapex1_m6_r_report.md`):

Let `IsInducedTree G S` mean that the induced subgraph `G.induce (S : Set V)` is
a tree (`IsTree`). Define `TreeLe G m := ∀ S : Finset V, IsInducedTree G S → S.card ≤ m`.

We prove:
1. **`star_is_induced_tree` (`W19` Lemma B):**
   For any `r ∈ R` and any subset `A ⊆ N(r) ∩ I` (`I` independent), `insert r A`
   is an **induced tree** of size `A.card + 1`.
   Hence `TreeLe G m → (N_I(r)).card + 1 ≤ m` (completely independent of `R`-edges!).
2. **`double_star_is_induced_tree` (`W29` `EX1` obstruction, generalized to ALL `G`):**
   For any adjacent pair `r₁, r₂ ∈ R` and subsets `A₁ ⊆ N(r₁) ∩ I \ N(r₂)`,
   `A₂ ⊆ N(r₂) ∩ I \ N(r₁)` (`I` independent), `{r₁, r₂} ∪ A₁ ∪ A₂` is an
   **induced tree** of size `2 + A₁.card + A₂.card`!
3. **`no_large_symdiff_edge_of_tree_le` (`W29` `EX1` Corollary):**
   If `TreeLe G m` and `r₁, r₂ ∈ R` have private `I`-neighbor sets `A₁, A₂` with
   `m < 2 + A₁.card + A₂.card`, then **`¬ G.Adj r₁ r₂`**!
   (On `W29`'s `EX1` at `m = 6`, `A₁ = {i₀, i₂, i₄, i₅}`, `A₂ = {i₁, i₃}` gives
   `2 + 4 + 2 = 8 > 6`, forcing `¬ G.Adj r₁ r₅` in every `tree ≤ 6` completion!)

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.GapEx1TreeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S` induces a tree in `G`. -/
def IsInducedTree (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).IsTree

/-- Every induced tree in `G` has at most `m` vertices. -/
def TreeLe (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ S : Finset V, IsInducedTree G S → S.card ≤ m

/-- **`W19` Lemma B (Star Induced Tree):**
For any vertex `r` and any independent set `A` with `r ∉ A` and every `a ∈ A`
adjacent to `r`, `insert r A` induces a tree (star) in `G`. -/
theorem star_is_induced_tree {G : SimpleGraph V}
    {r : V} {A : Finset V}
    (hrA : r ∉ A)
    (hA_indep : G.IsIndepSet (A : Set V))
    (hr_adj : ∀ a ∈ A, G.Adj r a) :
    IsInducedTree G (insert r A) := by
  let S := insert r A
  let H := G.induce (S : Set V)
  let r' : (S : Set V) := ⟨r, Finset.mem_insert_self r A⟩
  have hmem_case : ∀ x : (S : Set V), x = r' ∨ x.val ∈ A := by
    intro ⟨v, hv⟩
    rcases Finset.mem_insert.mp hv with rfl | hvA
    · exact Or.inl rfl
    · exact Or.inr hvA
  have hno_AA : ∀ x y : (S : Set V), x.val ∈ A → y.val ∈ A → ¬ H.Adj x y := by
    intro x y hx hy hadj
    exact hA_indep hx hy (G.ne_of_adj hadj) hadj
  have hconn : H.Connected := by
    have : Nonempty (S : Set V) := ⟨r'⟩
    refine ⟨fun x y => ?_⟩
    have hto_r : ∀ z : (S : Set V), H.Reachable z r' := by
      intro z
      rcases hmem_case z with rfl | hzA
      · exact SimpleGraph.Reachable.refl r'
      · exact (show H.Adj z r' from (hr_adj z.val hzA).symm).reachable
    exact (hto_r x).trans (hto_r y).symm
  have hacyc : H.IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    -- A cycle of length ≥ 3 in a star must contain two consecutive vertices in `A`!
    cases c with
    | nil => simp at hlen
    | @cons _ x₁ _ h01 c1 =>
      cases c1 with
      | nil => simp at hlen
      | @cons _ x₂ _ h12 c2 =>
        cases c2 with
        | nil => simp at hlen
        | @cons _ x₃ _ h23 c3 =>
          rcases hmem_case v with rfl | h0A
          · have h1A : x₁.val ∈ A := (hmem_case x₁).resolve_left
              (fun h => H.loopless.irrefl r' (h ▸ h01))
            have h2r : x₂ = r' := by
              rcases hmem_case x₂ with h | h2A
              · exact h
              · exact absurd h12 (hno_AA x₁ x₂ h1A h2A)
            have hnd' := hc.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd'
            have hr_end : r' ∈ (SimpleGraph.Walk.cons h23 c3).support :=
              SimpleGraph.Walk.end_mem_support _
            exact hnd'.2.1 (h2r ▸ SimpleGraph.Walk.end_mem_support c3)
          · rcases hmem_case x₁ with rfl | h1A
            · have h2A : x₂.val ∈ A := (hmem_case x₂).resolve_left
                (fun h => H.loopless.irrefl r' (h ▸ h12))
              have h3r : x₃ = r' := by
                rcases hmem_case x₃ with h | h3A
                · exact h
                · exact absurd h23 (hno_AA x₂ x₃ h2A h3A)
              have hnd' := hc.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd'
              have hmem_x3 : x₃ ∈ (SimpleGraph.Walk.cons h23 c3).support := by
                rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
              exact hnd'.1 (h3r ▸ hmem_x3)
            · exact absurd h01 (hno_AA v x₁ h0A h1A)
  exact ⟨hconn, hacyc⟩

/-- **`W19` Lemma B Corollary:** Under `TreeLe G m`, any vertex `r` has at most
`m - 1` neighbors inside any independent set `A` disjoint from `{r}`. -/
theorem card_indep_nbrs_le_of_tree_le {G : SimpleGraph V} {m : ℕ}
    (htree : TreeLe G m) {r : V} {A : Finset V}
    (hrA : r ∉ A) (hA_indep : G.IsIndepSet (A : Set V))
    (hr_adj : ∀ a ∈ A, G.Adj r a) :
    A.card + 1 ≤ m := by
  have h := htree (insert r A) (star_is_induced_tree hrA hA_indep hr_adj)
  rw [Finset.card_insert_of_notMem hrA] at h
  exact h

/-- **`W29` Double-Star Induced Tree (`EX1` obstruction, general `G`):**
Let `r₁, r₂` be adjacent vertices, and let `A₁, A₂` be disjoint subsets of an
independent set `I` (disjoint from `{r₁, r₂}`) such that `A₁` is complete to `r₁`
and anticomplete to `r₂`, while `A₂` is complete to `r₂` and anticomplete to `r₁`.
Then `{r₁, r₂} ∪ A₁ ∪ A₂` induces a tree (double star) in `G`! -/
theorem double_star_is_induced_tree {G : SimpleGraph V}
    {r₁ r₂ : V} (hr12 : G.Adj r₁ r₂)
    {A₁ A₂ : Finset V}
    (hdisjA : Disjoint A₁ A₂)
    (hr₁_not : r₁ ∉ A₁ ∪ A₂) (hr₂_not : r₂ ∉ A₁ ∪ A₂)
    (hI_indep : G.IsIndepSet ((A₁ ∪ A₂ : Finset V) : Set V))
    (hA₁_r₁ : ∀ a ∈ A₁, G.Adj r₁ a)
    (hA₁_no_r₂ : ∀ a ∈ A₁, ¬ G.Adj r₂ a)
    (hA₂_r₂ : ∀ a ∈ A₂, G.Adj r₂ a)
    (hA₂_no_r₁ : ∀ a ∈ A₂, ¬ G.Adj r₁ a) :
    IsInducedTree G (insert r₁ (insert r₂ (A₁ ∪ A₂))) := by
  let S := insert r₁ (insert r₂ (A₁ ∪ A₂))
  let H := G.induce (S : Set V)
  let x₁ : (S : Set V) := ⟨r₁, by simp [S]⟩
  let x₂ : (S : Set V) := ⟨r₂, by simp [S]⟩
  have hmem : ∀ z : (S : Set V), z = x₁ ∨ z = x₂ ∨ z.val ∈ A₁ ∨ z.val ∈ A₂ := by
    intro ⟨v, hv⟩
    have hv' : v ∈ S := hv
    simp only [S, Finset.mem_insert, Finset.mem_union] at hv'
    rcases hv' with rfl | rfl | hv1 | hv2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl hv1))
    · exact Or.inr (Or.inr (Or.inr hv2))
  -- Every vertex in `A₁ ∪ A₂` has degree 1 in `H`!
  have hdeg1_A₁ : ∀ {z y₁ y₂ : (S : Set V)}, z.val ∈ A₁ →
      H.Adj z y₁ → H.Adj z y₂ → y₁ = y₂ := by
    intro z y₁ y₂ hz hy₁ hy₂
    have huniq : ∀ y : (S : Set V), H.Adj z y → y = x₁ := by
      intro y hy
      rcases hmem y with rfl | rfl | h1 | h2
      · rfl
      · exact absurd hy.symm (hA₁_no_r₂ z.val hz)
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h1]) (G.ne_of_adj hy))
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h2]) (G.ne_of_adj hy))
    rw [huniq y₁ hy₁, huniq y₂ hy₂]
  have hdeg1_A₂ : ∀ {z y₁ y₂ : (S : Set V)}, z.val ∈ A₂ →
      H.Adj z y₁ → H.Adj z y₂ → y₁ = y₂ := by
    intro z y₁ y₂ hz hy₁ hy₂
    have huniq : ∀ y : (S : Set V), H.Adj z y → y = x₂ := by
      intro y hy
      rcases hmem y with rfl | rfl | h1 | h2
      · exact absurd hy.symm (hA₂_no_r₁ z.val hz)
      · rfl
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h1]) (G.ne_of_adj hy))
      · exact absurd hy (hI_indep (by simp [hz]) (by simp [h2]) (G.ne_of_adj hy))
    rw [huniq y₁ hy₁, huniq y₂ hy₂]
  have hconn : H.Connected := by
    have : Nonempty (S : Set V) := ⟨x₁⟩
    refine ⟨fun a b => ?_⟩
    have hto : ∀ z : (S : Set V), H.Reachable z x₁ := by
      intro z
      rcases hmem z with rfl | rfl | h1 | h2
      · exact SimpleGraph.Reachable.refl x₁
      · exact (show H.Adj x₂ x₁ from hr12.symm).reachable
      · exact (show H.Adj z x₁ from (hA₁_r₁ z.val h1).symm).reachable
      · exact (show H.Adj z x₂ from (hA₂_r₂ z.val h2).symm).reachable.trans
          (show H.Adj x₂ x₁ from hr12.symm).reachable
    exact (hto a).trans (hto b).symm
  have hacyc : H.IsAcyclic := by
    intro v c hc
    -- No vertex in `A₁ ∪ A₂` can lie on a cycle (degree 1 ⇒ contradicts `IsCycle`!).
    have hno_in_A : ∀ w ∈ c.support, w = x₁ ∨ w = x₂ := by
      intro w hw
      have hnot_deg1 : ¬ (∀ y₁ y₂ : (S : Set V), H.Adj w y₁ → H.Adj w y₂ → y₁ = y₂) := by
        intro huniq
        let c' := c.rotate w hw
        have hc' : c'.IsCycle := hc.rotate hw
        have hlen' : 3 ≤ c'.length := hc'.three_le_length
        have hsnd_eq : c'.snd = c'.penultimate :=
          huniq c'.snd c'.penultimate (c'.adj_snd hc'.not_nil) (c'.adj_penultimate hc'.not_nil).symm
        have hrev_ne := hc'.snd_ne_penultimate
        exact hrev_ne hsnd_eq
      rcases hmem w with rfl | rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (fun y₁ y₂ hy₁ hy₂ => hdeg1_A₁ h1 hy₁ hy₂) hnot_deg1
      · exact absurd (fun y₁ y₂ hy₁ hy₂ => hdeg1_A₂ h2 hy₁ hy₂) hnot_deg1
    -- A cycle supported entirely in `{x₁, x₂}` cannot have length ≥ 3!
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hsub : ∀ w ∈ c.support.tail, w = x₁ ∨ w = x₂ :=
      fun w hw => hno_in_A w (List.mem_of_mem_tail hw)
    have hcard_le : c.support.tail.toFinset.card ≤ ({x₁, x₂} : Finset (S : Set V)).card := by
      apply Finset.card_le_card
      intro w hw
      simp only [List.mem_toFinset] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hsub w hw
    rw [List.toFinset_card_of_nodup hnd, List.length_tail, SimpleGraph.Walk.length_support] at hcard_le
    have h2 : ({x₁, x₂} : Finset (S : Set V)).card ≤ 2 := Finset.card_le_two
    omega
  exact ⟨hconn, hacyc⟩

/-- **`W29` `EX1` Corollary (No Large-Symmetric-Difference Edge under `TreeLe G m`):**
If `TreeLe G m` and `A₁, A₂` are disjoint private `I`-neighbor sets of `r₁, r₂`
with `m < 2 + A₁.card + A₂.card`, then **`¬ G.Adj r₁ r₂`**! -/
theorem no_large_symdiff_edge_of_tree_le {G : SimpleGraph V} {m : ℕ}
    (htree : TreeLe G m)
    {r₁ r₂ : V} {A₁ A₂ : Finset V}
    (hr12_ne : r₁ ≠ r₂)
    (hdisjA : Disjoint A₁ A₂)
    (hr₁_not : r₁ ∉ A₁ ∪ A₂) (hr₂_not : r₂ ∉ A₁ ∪ A₂)
    (hI_indep : G.IsIndepSet ((A₁ ∪ A₂ : Finset V) : Set V))
    (hA₁_r₁ : ∀ a ∈ A₁, G.Adj r₁ a)
    (hA₁_no_r₂ : ∀ a ∈ A₁, ¬ G.Adj r₂ a)
    (hA₂_r₂ : ∀ a ∈ A₂, G.Adj r₂ a)
    (hA₂_no_r₁ : ∀ a ∈ A₂, ¬ G.Adj r₁ a)
    (hbig : m < 2 + A₁.card + A₂.card) :
    ¬ G.Adj r₁ r₂ := by
  intro hadj
  have hle := htree (insert r₁ (insert r₂ (A₁ ∪ A₂)))
    (double_star_is_induced_tree hadj hdisjA hr₁_not hr₂_not hI_indep
      hA₁_r₁ hA₁_no_r₂ hA₂_r₂ hA₂_no_r₁)
  have hcard : (insert r₁ (insert r₂ (A₁ ∪ A₂))).card = 2 + A₁.card + A₂.card := by
    have hnot1 : r₁ ∉ insert r₂ (A₁ ∪ A₂) := by
      simp [hr12_ne, hr₁_not]
    rw [Finset.card_insert_of_notMem hnot1,
        Finset.card_insert_of_notMem hr₂_not,
        Finset.card_union_of_disjoint hdisjA]
    omega
  omega

end ProofGen.Conjecture199.GapEx1TreeBound
