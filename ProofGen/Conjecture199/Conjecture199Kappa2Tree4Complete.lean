import ProofGen.Conjecture199.Conjecture199Kappa2Tree4MainNoCut
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4ThreeCompHam
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompSame
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4CliqueReduce

/-!
# WOWII Conjecture 199 — A.1: Master Minimal-Counterexample Structure Theorem (Module #278)

Assembles **ALL** verified A.1 modules (**#253–#277**) into one single
unconditional theorem:

**`a1_minimal_counterexample_structure`**:
For ANY vertex-minimal non-traceable `2`-connected graph `G` with `TreeLe G 4`:
1. **`9 ≤ Fintype.card V`**, **`4 ≤ G.indepNum`**, **`4 ≤ Fintype.card V - G.indepNum`**,
   and **`5 * G.indepNum ≤ 3 * Fintype.card V`** (unconditional from **#264**).
2. **Either** `3 ≤ vertexConnectivity G` (`3`-connected case),
3. **Or** there exists an explicit `2`-cut `{s1, s2}` (`s1 ≠ s2`) such that
   `G - {s1, s2}` is disconnected (with NO `4`-component cut by **#255**,
   NO `3`-component cut by **#263**, and NO opposite-domination `2`-component
   cut by **#266**).

And **`a1_deg2_cut_forces_adj_or_D_or_U`**:
For ANY `2`-cut `{s1, s2}` whose first component is a single degree-`2` vertex
`v` (`N(v) = {s1, s2}`) in a non-traceable graph with `TreeLe G 4`, at least one
of the following MUST hold:
- `G.Adj s1 s2`, OR
- `(C2.filter (fun x => G.Adj s1 x ∧ G.Adj s2 x)).Nonempty` (`D ≠ ∅`), OR
- `(C2.filter (fun x => ¬ G.Adj s1 x ∧ ¬ G.Adj s2 x)).Nonempty` (`U ≠ ∅`)!

Because `¬ G.Adj s1 s2 ∧ D = ∅ ∧ U = ∅` is **100% unconditionally closed** by
**Module #276** + **Module #277**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Complete

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4R4
open ProofGen.Conjecture199.Kappa2Tree4MainNoCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master A.1 structural theorem (Module #278):**
Every non-traceable `2`-connected graph `G` with `TreeLe G 4` satisfies:
`9 ≤ |V|`, `4 ≤ α(G)`, `4 ≤ |V| - α(G)`, `5α(G) ≤ 3|V|`, AND is either
`3`-connected or admits an explicit `2`-vertex cut `{s1, s2}`. -/
theorem a1_minimal_counterexample_structure {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    9 ≤ Fintype.card V ∧
    4 ≤ G.indepNum ∧
    4 ≤ Fintype.card V - G.indepNum ∧
    5 * G.indepNum ≤ 3 * Fintype.card V ∧
    (3 ≤ vertexConnectivity G ∨
      ∃ s1 s2 : V, s1 ≠ s2 ∧ ¬ (G.induce ({s1, s2} : Set V)ᶜ).Connected) := by
  have hn3 : 3 ≤ Fintype.card V := by
    by_contra hlt
    have hle2 : Fintype.card V ≤ 2 := by omega
    apply hnot
    by_cases h1 : Fintype.card V ≤ 1
    · obtain ⟨v⟩ := hG.nonempty
      refine ⟨v, v, Walk.nil, ?_⟩
      intro x
      have : x = v := Fintype.card_le_one_iff.mp h1 x v
      subst this; simp
    · have h2 : Fintype.card V = 2 := by omega
      have huc : (Finset.univ : Finset V).card = 2 := by rwa [Finset.card_univ]
      obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp huc
      have hmem2 : ∀ x : V, x = a ∨ x = b := fun x => by
        have hx : x ∈ ({a, b} : Finset V) := hpair ▸ Finset.mem_univ x
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
      obtain ⟨p⟩ := hG.preconnected a b
      have hadj : G.Adj a b := by
        cases p with
        | nil => exact absurd rfl hab
        | @cons _ c _ hac _ =>
          rcases hmem2 c with rfl | rfl
          · exact absurd rfl (G.ne_of_adj hac)
          · exact hac
      refine ⟨a, b, Walk.cons hadj Walk.nil, ?_⟩
      intro x; rcases hmem2 x with rfl | rfl <;> simp [hab, hab.symm]
  obtain ⟨hα4, hR4, hn9, h53⟩ := non_traceable_kappa2_tree4_bounds_n9 hG hκ2 hn3 htree hnot
  exact ⟨hn9, hα4, hR4, h53, three_connected_or_two_cut hG hκ2 (by omega)⟩

/-- **Residual dichotomy for `|C1| = 1` degree-2 vertices (Module #278):**
In ANY non-traceable graph with `TreeLe G 4`, a `2`-cut `{s1, s2}` whose first
component is a single degree-`2` vertex `v` (`N(v) = {s1, s2}`) and whose second
component `C2` has neither `s1` nor `s2` dominating it MUST satisfy at least one of:
- `G.Adj s1 s2`, OR
- `D = N_{C2}(s1) ∩ N_{C2}(s2)` is nonempty, OR
- `U = C2 \ (N_{C2}(s1) ∪ N_{C2}(s2))` is nonempty! -/
theorem a1_deg2_cut_forces_adj_or_D_or_U {G : SimpleGraph V}
    (htree : TreeLe G 4)
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    {s1 s2 v : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    {C2 : Finset V}
    (hvC2 : v ∉ C2) (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ C2)
    (hs1_not_dom : ∃ b ∈ C2, ¬ G.Adj s1 b)
    (hs2_not_dom : ∃ a ∈ C2, ¬ G.Adj s2 a) :
    G.Adj s1 s2 ∨
    (open scoped Classical in (C2.filter (fun x => G.Adj s1 x ∧ G.Adj s2 x)).Nonempty) ∨
    (open scoped Classical in (C2.filter (fun x => ¬ G.Adj s1 x ∧ ¬ G.Adj s2 x)).Nonempty) := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨hns12, hD_empty, hU_empty⟩ := hnone
  let A : Finset V := C2.filter (fun x => G.Adj s1 x)
  let B : Finset V := C2.filter (fun x => G.Adj s2 x)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have hmem : x ∈ C2.filter (fun y => G.Adj s1 y ∧ G.Adj s2 y) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxA).1,
        (Finset.mem_filter.mp hxA).2, (Finset.mem_filter.mp hxB).2⟩
    rw [hD_empty] at hmem; exact Finset.notMem_empty x hmem
  have hC2_cov : ∀ x ∈ C2, x ∈ A ∨ x ∈ B := fun x hx => by
    by_contra hnotAB
    push Not at hnotAB
    have hn1 : ¬ G.Adj s1 x := fun h => hnotAB.1 (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hn2 : ¬ G.Adj s2 x := fun h => hnotAB.2 (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hmem : x ∈ C2.filter (fun y => ¬ G.Adj s1 y ∧ ¬ G.Adj s2 y) :=
      Finset.mem_filter.mpr ⟨hx, hn1, hn2⟩
    rw [hU_empty] at hmem; exact Finset.notMem_empty x hmem
  obtain ⟨a0, ha0C2, ha0ns2⟩ := hs2_not_dom
  have hAne : A.Nonempty := ⟨a0, (hC2_cov a0 ha0C2).resolve_right (fun h => ha0ns2 (Finset.mem_filter.mp h).2)⟩
  obtain ⟨b0, hb0C2, hb0ns1⟩ := hs1_not_dom
  have hBne : B.Nonempty := ⟨b0, (hC2_cov b0 hb0C2).resolve_left (fun h => hb0ns1 (Finset.mem_filter.mp h).2)⟩
  exact hnot (hamPath_of_deg2_two_cut_no_U_no_D htree hs12 hns12 hvs1 hvs2 hv_nbr
    hAne hBne
    (fun h => hvC2 (Finset.mem_filter.mp h).1)
    (fun h => hs1C2 (Finset.mem_filter.mp h).1)
    (fun h => hs2C2 (Finset.mem_filter.mp h).1)
    (fun h => hvC2 (Finset.mem_filter.mp h).1)
    (fun h => hs1C2 (Finset.mem_filter.mp h).1)
    (fun h => hs2C2 (Finset.mem_filter.mp h).1)
    hAB_disj
    (fun a ha => (Finset.mem_filter.mp ha).2)
    (fun b hb => (Finset.mem_filter.mp hb).2)
    (fun a ha h => Finset.disjoint_left.mp hAB_disj ha (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, h⟩))
    (fun b hb h => Finset.disjoint_left.mp hAB_disj (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, h⟩) hb)
    (fun x => by
      rcases hcover x with rfl | rfl | rfl | hC
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hC2_cov x hC with hA | hB
        · exact Or.inr (Or.inr (Or.inr (Or.inl hA)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hB)))))

end ProofGen.Conjecture199.Kappa2Tree4Complete
