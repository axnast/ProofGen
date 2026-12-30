import ProofGen.Conjecture199.Conjecture199Kappa3Tree4Star2Chain

/-!
# WOWII Conjecture 199 — A.1: Universal Singleton-Edge Domination Law (Module #392)

Proves a **5-line universal `TreeLe G 4` theorem** with ZERO extra assumptions:

1. **`tree4_singleton_adj_multi_subset`**:
   For ANY independent set `I`, ANY `rx, rz ∉ I` with `N_I(rx) = {x}` and `2 ≤ |N_I(rz)|`:
   **`G.Adj rx rz → x ∈ N_I(rz)`**!
   (Proof: if `x ∉ N_I(rz)`, the double star on `rx ~ rz` has `|P1| + |P2| ≥ 1 + 2 = 3 > 2`.)
2. **`tree4_singleton_edge_forces_both_in_multi`**:
   For ANY independent set `I`, ANY `rx, ry, rz ∉ I` with `N_I(rx) = {x}`, `N_I(ry) = {y}` (`x ≠ y`),
   and `2 ≤ |N_I(rz)|`:
   **`G.Adj rx ry → G.Adj rx rz → x ∈ N_I(rz) ∧ y ∈ N_I(rz)`**!
   (Proof: by (1), `x ∈ N_I(rz)`; if `y ∉ N_I(rz)`, then `¬ G.Adj ry rz` by (1), and for any
   `a ∈ N_I(rz) \ {x}`, `a — rz — rx — ry — y` is an induced `P₅`, contradicting `TreeLe G 4`!)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4SingletonEdge

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa3Tree4SetFamily

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. A singleton `{x}` adjacent to any `rz ∉ I` with `|N_I(rz)| ≥ 2` satisfies `x ∈ N_I(rz)`
(Module #392).** -/
theorem tree4_singleton_adj_multi_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {x rx rz : V}
    (hrxI : rx ∉ I) (hrzI : rz ∉ I)
    (hNx : I.filter (G.Adj rx) = {x})
    (hz_ge2 : 2 ≤ (I.filter (G.Adj rz)).card)
    (hadj : G.Adj rx rz) :
    x ∈ I.filter (G.Adj rz) := by
  by_contra hx_not
  have h12 : ¬ I.filter (G.Adj rx) ⊆ I.filter (G.Adj rz) := fun h =>
    hx_not (h (by rw [hNx]; simp))
  have h21 : ¬ I.filter (G.Adj rz) ⊆ I.filter (G.Adj rx) := fun h => by
    have hle := Finset.card_le_card h
    rw [hNx, Finset.card_singleton] at hle
    omega
  have ⟨_, hc2⟩ := tree4_adj_in_R_incomp_priv_one htree hI hrxI hrzI hadj h12 h21
  have hsub : I.filter (G.Adj rz) \ I.filter (G.Adj rx) = I.filter (G.Adj rz) := by
    ext w; simp only [Finset.mem_sdiff, and_iff_left_iff_imp]
    intro hw; rw [hNx, Finset.mem_singleton]; rintro rfl; exact hx_not hw
  rw [hsub] at hc2
  omega

/-- **2. Universal Singleton-Edge Domination Law (Module #392):**
If `rx ~ ry` connects two distinct singletons `{x}` and `{y}` (`x ≠ y`), and `rx ~ rz` where
`|N_I(rz)| ≥ 2`, then **`x ∈ N_I(rz) ∧ y ∈ N_I(rz)`**! -/
theorem tree4_singleton_edge_forces_both_in_multi {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {x y rx ry rz : V}
    (hxy : x ≠ y)
    (hrxI : rx ∉ I) (hryI : ry ∉ I) (hrzI : rz ∉ I)
    (hNx : I.filter (G.Adj rx) = {x})
    (hNy : I.filter (G.Adj ry) = {y})
    (hz_ge2 : 2 ≤ (I.filter (G.Adj rz)).card)
    (hxy_e : G.Adj rx ry) (hxz_e : G.Adj rx rz) :
    x ∈ I.filter (G.Adj rz) ∧ y ∈ I.filter (G.Adj rz) := by
  have hx_in : x ∈ I.filter (G.Adj rz) :=
    tree4_singleton_adj_multi_subset htree hI hrxI hrzI hNx hz_ge2 hxz_e
  refine ⟨hx_in, ?_⟩
  by_contra hy_not
  have hzy_no : ¬ G.Adj ry rz := fun h =>
    hy_not (tree4_singleton_adj_multi_subset htree hI hryI hrzI hNy hz_ge2 h)
  have hex : (I.filter (G.Adj rz) \ {x}).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx_in), Finset.card_singleton]
    omega
  obtain ⟨a, ha⟩ := hex
  have haz : a ∈ I.filter (G.Adj rz) := (Finset.mem_sdiff.mp ha).1
  have hax : a ≠ x := by simpa using (Finset.mem_sdiff.mp ha).2
  have haI : a ∈ I := (Finset.mem_filter.mp haz).1
  have hrz_a : G.Adj rz a := (Finset.mem_filter.mp haz).2
  have hay : a ≠ y := fun h => hy_not (h ▸ haz)
  have hy_mem : y ∈ I.filter (G.Adj ry) := by rw [hNy]; simp
  have hyI : y ∈ I := (Finset.mem_filter.mp hy_mem).1
  have hry_y : G.Adj ry y := (Finset.mem_filter.mp hy_mem).2
  have hna_rx : ¬ G.Adj a rx := fun h => by
    have : a ∈ ({x} : Finset V) := by rw [← hNx]; exact Finset.mem_filter.mpr ⟨haI, h.symm⟩
    simp [hax] at this
  have hna_ry : ¬ G.Adj a ry := fun h => by
    have : a ∈ ({y} : Finset V) := by rw [← hNy]; exact Finset.mem_filter.mpr ⟨haI, h.symm⟩
    simp [hay] at this
  have hny_rz : ¬ G.Adj rz y := fun h => hy_not (Finset.mem_filter.mpr ⟨hyI, h⟩)
  have hny_rx : ¬ G.Adj rx y := fun h => by
    have : y ∈ ({x} : Finset V) := by rw [← hNx]; exact Finset.mem_filter.mpr ⟨hyI, h⟩
    simp [hxy.symm] at this
  have hrx_ry_ne : rx ≠ ry := G.ne_of_adj hxy_e
  have hrx_rz_ne : rx ≠ rz := G.ne_of_adj hxz_e
  have hry_rz_ne : ry ≠ rz := fun h => hy_not (by rw [← h, hNy]; simp)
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

end ProofGen.Conjecture199.Kappa3Tree4SingletonEdge
