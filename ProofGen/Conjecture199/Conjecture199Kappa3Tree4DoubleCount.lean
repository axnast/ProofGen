import ProofGen.Conjecture199.Conjecture199Kappa3Tree4DoubleStarSymDiff

/-!
# WOWII Conjecture 199 — A.1: Double-Counting `κ·α ≤ 3·(n - α)` & `P₅`-on-`R` Law (Module #357)

**Major sharpening of `#352` for `κ ≥ 3, TreeLe G 4`:**

For ANY maximum independent set `I` (`|I| = α`) and `R = V \ I` (`|R| = n - α`):
- Every `x ∈ I` has ALL its neighbors in `R`, so `κ ≤ deg_R(x)` ⇒ **`κ · α ≤ |E(I, R)|`**.
- By `K_{1,4}`-freeness (`TreeLe G 4`), every `r ∈ R` has `deg_I(r) ≤ 3` ⇒ **`|E(I, R)| ≤ 3 · (n - α)`**.

1. **`kappa_tree4_indep_double_count`**:
   **`κ · α(G) ≤ 3 · (|V| - α(G))`** for ALL `κ`-connected `TreeLe G 4` graphs!
2. **`kappa3_tree4_non_traceable_ten_vertices`**:
   For ANY hypothetical non-traceable `3`-connected `TreeLe G 4` graph:
   - **`2 · α(G) ≤ |V|`** (strictly beating `#352`'s `5 · α ≤ 3 · n`!), AND
   - **`10 ≤ |V|`** (strictly beating `#352`'s `9 ≤ |V|`!)!
3. **`tree4_p5_on_R_forces_hit`**:
   For ANY independent set `I` and ANY induced `P₃ = (r1 — r3 — r2)` outside `I`
   with private neighbors `x ∈ N_I(r1) \ N_I(r2)` and `y ∈ N_I(r2) \ N_I(r1)`:
   **`G.Adj r3 x ∨ G.Adj r3 y`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4DoubleCount

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa3Tree4Traceable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Double-counting bound `κ · α(G) ≤ 3 · (|V| - α(G))` (Module #357):**
Combines `δ(G) ≥ κ` on `I` with `K_{1,4}`-freeness (`deg_I(r) ≤ 3`) on `V \ I`! -/
theorem kappa_tree4_indep_double_count {G : SimpleGraph V}
    (hG : G.Connected) (hκ1 : 1 ≤ vertexConnectivity G)
    (htree : TreeLe G 4) :
    vertexConnectivity G * G.indepNum ≤ 3 * (Fintype.card V - G.indepNum) := by
  classical
  obtain ⟨I, hI, hIcard⟩ := G.exists_isNIndepSet_indepNum
  let R : Finset V := Finset.univ \ I
  have hRcard : R.card = Fintype.card V - G.indepNum := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hIcard]
  have hdeg_ge : ∀ x ∈ I, vertexConnectivity G ≤ (R.filter (G.Adj x)).card := by
    intro x hxI
    have hdeg_x : vertexConnectivity G ≤ (Finset.univ.filter (G.Adj x)).card := by
      let N := Finset.univ.filter (G.Adj x)
      have hκ_le : vertexConnectivity G ≤ N.card := by
        unfold vertexConnectivity; rw [ite_eq_left hG]
        by_cases hcard : N.card = Fintype.card V - 1
        · exact Nat.sInf_le ⟨N, rfl, Or.inr hcard⟩
        · have hxN : x ∉ N := fun h => G.loopless.irrefl x (Finset.mem_filter.mp h).2
          have hex : ∃ y : V, y ≠ x ∧ y ∉ N := by
            by_contra hall; push Not at hall
            have hEq : N = Finset.univ.erase x := by
              ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              exact ⟨fun h => fun he => hxN (he ▸ h), hall y⟩
            exact hcard (by rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ])
          obtain ⟨y, hyx, hyN⟩ := hex
          have hnc : ¬ (G.induce (N : Set V)ᶜ).Connected := by
            intro hconn
            obtain ⟨p⟩ := hconn.preconnected ⟨x, hxN⟩ ⟨y, hyN⟩
            cases p with
            | nil => exact hyx rfl
            | @cons _ z _ hxz _ =>
              exact z.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩)
          exact Nat.sInf_le ⟨N, rfl, Or.inl hnc⟩
      exact hκ_le
    have hsub : Finset.univ.filter (G.Adj x) ⊆ R.filter (G.Adj x) := fun y hy => by
      have hadj := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ?_⟩, hadj⟩
      intro hyI
      exact hI hxI hyI (G.ne_of_adj hadj) hadj
    exact hdeg_x.trans (Finset.card_le_card hsub)
  have hdeg_le : ∀ r ∈ R, (I.filter (G.Adj r)).card ≤ 3 := fun r hrR => by
    have hrI : r ∉ I := (Finset.mem_sdiff.mp hrR).2
    exact indep_nbrs_le_three_of_tree_le_4 htree (fun h => hrI (Finset.mem_filter.mp h).1)
      (fun x hx z hz hxz ha => hI (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1 hxz ha)
      (fun x hx => (Finset.mem_filter.mp hx).2)
  have hsum_eq :
      ∑ x ∈ I, (R.filter (G.Adj x)).card = ∑ r ∈ R, (I.filter (G.Adj r)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  have hlo : vertexConnectivity G * I.card ≤ ∑ x ∈ I, (R.filter (G.Adj x)).card := by
    calc vertexConnectivity G * I.card
        = ∑ _x ∈ I, vertexConnectivity G := by simp [mul_comm]
      _ ≤ ∑ x ∈ I, (R.filter (G.Adj x)).card := Finset.sum_le_sum hdeg_ge
  have hhi : ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ 3 * R.card := by
    calc ∑ r ∈ R, (I.filter (G.Adj r)).card
        ≤ ∑ _r ∈ R, 3 := Finset.sum_le_sum hdeg_le
      _ = 3 * R.card := by simp [mul_comm]
  have hRcard' : R.card = Fintype.card V - I.card := by rw [hRcard, hIcard]
  rw [← hIcard, ← hRcard']
  omega

/-- **Sharpened `2·α(G) ≤ |V|` and `10 ≤ |V|` for any hypothetical non-traceable
`3`-connected `TreeLe G 4` graph (Module #357)!** -/
theorem kappa3_tree4_non_traceable_ten_vertices {G : SimpleGraph V}
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn3 : 3 ≤ Fintype.card V) (htree : TreeLe G 4)
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    2 * G.indepNum ≤ Fintype.card V ∧ 10 ≤ Fintype.card V := by
  have hdc := kappa_tree4_indep_double_count hG (by omega) htree
  obtain ⟨_, hα5, _, _, _, _, _⟩ :=
    kappa3_tree4_non_traceable_exact_bounds hG hκ3 hn3 htree hnot
  have h3α : 3 * G.indepNum ≤ 3 * (Fintype.card V - G.indepNum) :=
    (Nat.mul_le_mul_right _ hκ3).trans hdc
  omega

/-- **`P₅`-on-`R` law (Module #357):**
If `r1 — r3 — r2` is an induced `P₃` outside an independent set `I`, and
`x ∈ N_I(r1) \ N_I(r2)`, `y ∈ N_I(r2) \ N_I(r1)` are distinct, then
**`G.Adj r3 x ∨ G.Adj r3 y`**! -/
theorem tree4_p5_on_R_forces_hit {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 r3 x y : V}
    (hr12_ne : r1 ≠ r2)
    (hr1I : r1 ∉ I) (hr2I : r2 ∉ I) (hr3I : r3 ∉ I)
    (hxI : x ∈ I) (hyI : y ∈ I) (hxy : x ≠ y)
    (hr13 : G.Adj r1 r3) (hr32 : G.Adj r3 r2) (hn12 : ¬ G.Adj r1 r2)
    (hr1x : G.Adj r1 x) (hn2x : ¬ G.Adj r2 x)
    (hr2y : G.Adj r2 y) (hn1y : ¬ G.Adj r1 y) :
    G.Adj r3 x ∨ G.Adj r3 y := by
  by_contra hno; push Not at hno
  obtain ⟨hn3x, hn3y⟩ := hno
  have hnd : ([x, r1, r3, r2, y] : List V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hr1I (h ▸ hxI), fun h => hr3I (h ▸ hxI),
             fun h => hr2I (h ▸ hxI), hxy⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨G.ne_of_adj hr13, hr12_ne, fun h => hr1I (h ▸ hyI)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨G.ne_of_adj hr32, fun h => hr3I (h ▸ hyI)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => hr2I (h ▸ hyI)
  exact no_induced_p5_of_tree_le_4 htree hr1x.symm hr13 hr32 hr2y
    (fun h => hn3x h.symm) (fun h => hn2x h.symm) (hI hxI hyI hxy)
    hn12 hn1y hn3y hnd

end ProofGen.Conjecture199.Kappa3Tree4DoubleCount
