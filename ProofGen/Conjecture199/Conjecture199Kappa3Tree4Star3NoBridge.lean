import ProofGen.Conjecture199.Conjecture199Kappa3Tree4Star3Card2

/-!
# WOWII Conjecture 199 — A.1: Star-3 No-Bridge Law & Complete Star-2 Multipartite Join (Module #390)

1. **`tree4_star3_no_singleton_chain_to_triple`**:
   In a `3`-set star around `{a, b}`, if `rx, ry, rz ∉ I` satisfy `N_I(rx) = {x}`,
   `N_I(ry) = {y}`, `N_I(rz) = {a, b, x}` (`a, b, x, y` distinct in `I`), then
   **`¬ (G.Adj rx ry ∧ G.Adj rx rz)`** (else `a — rz — rx — ry — y` is an induced `P₅`!).
2. **`tree4_star2_complete_multipartite`**:
   For ANY `rx, ry ∉ I` with `N_I(rx) = {a, x}` and `N_I(ry) = {a, y}` (`a, x, y` distinct in `I`),
   **`G.Adj rx ry`** is forced unconditionally!
3. **`tree4_star2_no_singleton_adj_pair`**:
   For ANY `rx, ry ∉ I` with `N_I(rx) = {x}` (`x ∉ {a, y}`) and `N_I(ry) = {a, y}`,
   **`¬ G.Adj rx ry`** (`|P1| + |P2| = 1 + 2 = 3 > 2`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4Star3NoBridge

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa3Tree4SetFamily
open ProofGen.Conjecture199.Kappa3Tree4Star3Card2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. No singleton edge `{x}—{y}` can attach to `{a, b, x}` (Module #390):**
`a — rz — rx — ry — y` would be an induced `P₅`! -/
theorem tree4_star3_no_singleton_chain_to_triple {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {a b x y rx ry rz : V}
    (haI : a ∈ I) (hyI : y ∈ I)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    (hrxI : rx ∉ I) (hryI : ry ∉ I) (hrzI : rz ∉ I)
    (hNx : I.filter (G.Adj rx) = {x})
    (hNy : I.filter (G.Adj ry) = {y})
    (hNz : I.filter (G.Adj rz) = {a, b, x}) :
    ¬ (G.Adj rx ry ∧ G.Adj rx rz) := by
  rintro ⟨hxy_e, hxz_e⟩
  have hzy_no : ¬ G.Adj ry rz :=
    tree4_star3_no_singleton_adj_triple htree hI hab hax hbx hay.symm hby.symm hxy.symm
      hryI hrzI hNy hNz
  have hrz_a : G.Adj rz a := (Finset.mem_filter.mp (by rw [hNz]; simp : a ∈ I.filter (G.Adj rz))).2
  have hry_y : G.Adj ry y := (Finset.mem_filter.mp (by rw [hNy]; simp : y ∈ I.filter (G.Adj ry))).2
  have hna_rx : ¬ G.Adj a rx := fun h => by
    have : a ∈ ({x} : Finset V) := by rw [← hNx]; exact Finset.mem_filter.mpr ⟨haI, h.symm⟩
    simp [hax] at this
  have hna_ry : ¬ G.Adj a ry := fun h => by
    have : a ∈ ({y} : Finset V) := by rw [← hNy]; exact Finset.mem_filter.mpr ⟨haI, h.symm⟩
    simp [hay] at this
  have hny_rz : ¬ G.Adj rz y := fun h => by
    have : y ∈ ({a, b, x} : Finset V) := by rw [← hNz]; exact Finset.mem_filter.mpr ⟨hyI, h⟩
    simp [hay.symm, hby.symm, hxy.symm] at this
  have hny_rx : ¬ G.Adj rx y := fun h => by
    have : y ∈ ({x} : Finset V) := by rw [← hNx]; exact Finset.mem_filter.mpr ⟨hyI, h⟩
    simp [hxy.symm] at this
  have hrx_ry_ne : rx ≠ ry := G.ne_of_adj hxy_e
  have hrx_rz_ne : rx ≠ rz := G.ne_of_adj hxz_e
  have hry_rz_ne : ry ≠ rz := fun h => by
    have hy_in : y ∈ ({a, b, x} : Finset V) := by
      rw [← hNz, ← h, hNy]; simp
    simp [hay.symm, hby.symm, hxy.symm] at hy_in
  exact no_induced_p5_of_tree_le_4 htree
    (v0 := a) (v1 := rz) (v2 := rx) (v3 := ry) (v4 := y)
    hrz_a.symm hxz_e.symm hxy_e hry_y
    hna_rx hna_ry (fun h => hI haI hyI hay h)
    (fun h => hzy_no h.symm) hny_rz hny_rx
    (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨fun h : a = rz => hrzI (h ▸ haI),
              fun h : a = rx => hrxI (h ▸ haI),
              fun h : a = ry => hryI (h ▸ haI), hay⟩,
             ⟨hrx_rz_ne.symm, hry_rz_ne.symm,
              fun h : rz = y => hrzI (h ▸ hyI)⟩,
             ⟨hrx_ry_ne, fun h : rx = y => hrxI (h ▸ hyI)⟩,
             ⟨fun h : ry = y => hryI (h ▸ hyI), not_false⟩⟩)

/-- **2. Complete multipartite join in a `2`-set star (Module #390):**
For ANY `rx, ry ∉ I` with `N_I(rx) = {a, x}` and `N_I(ry) = {a, y}` (`a, x, y` distinct),
**`G.Adj rx ry`** holds unconditionally! -/
theorem tree4_star2_complete_multipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {a x y rx ry : V}
    (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y)
    (hrxI : rx ∉ I) (hryI : ry ∉ I)
    (hNx : I.filter (G.Adj rx) = {a, x})
    (hNy : I.filter (G.Adj ry) = {a, y}) :
    G.Adj rx ry := by
  have hhit : (I.filter (G.Adj rx) ∩ I.filter (G.Adj ry)).Nonempty :=
    ⟨a, Finset.mem_inter.mpr ⟨by rw [hNx]; simp, by rw [hNy]; simp⟩⟩
  rcases tree4_set_family_dichotomy htree hI hrxI hryI hhit with hsub | hsub | ⟨hadj, _, _⟩
  · have hx : x ∈ I.filter (G.Adj ry) := hsub (by rw [hNx]; simp)
    rw [hNy] at hx; simp [hax.symm, hxy] at hx
  · have hy : y ∈ I.filter (G.Adj rx) := hsub (by rw [hNy]; simp)
    rw [hNx] at hy; simp [hay.symm, hxy.symm] at hy
  · exact hadj

/-- **3. No singleton `{x}` (`x ∉ {a, y}`) can be adjacent to `{a, y}` (Module #390).** -/
theorem tree4_star2_no_singleton_adj_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {a x y rx ry : V}
    (hay : a ≠ y) (hxa : x ≠ a) (hxy : x ≠ y)
    (hrxI : rx ∉ I) (hryI : ry ∉ I)
    (hNx : I.filter (G.Adj rx) = {x})
    (hNy : I.filter (G.Adj ry) = {a, y}) :
    ¬ G.Adj rx ry :=
  tree4_star3_no_singleton_adj_pair htree hI hay hxa hxy hrxI hryI hNx hNy

end ProofGen.Conjecture199.Kappa3Tree4Star3NoBridge
