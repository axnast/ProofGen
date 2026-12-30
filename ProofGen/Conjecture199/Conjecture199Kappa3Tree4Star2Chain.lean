import ProofGen.Conjecture199.Conjecture199Kappa3Tree4Star3NoBridge

/-!
# WOWII Conjecture 199 — A.1: Star-2 No-Bridge Law & Universal Pair-in-Triple Law (Module #391)

1. **`tree4_star2_no_singleton_chain_to_pair`**:
   If `rx, ry, rz ∉ I` satisfy `N_I(rx) = {x}`, `N_I(ry) = {y}`, `N_I(rz) = {a, x}`
   (`a, x, y` distinct in `I`), then **`¬ (G.Adj rx ry ∧ G.Adj rx rz)`**
   (else `a — rz — rx — ry — y` is an induced `P₅`!).
2. **`tree4_pair_subset_triple_of_hit`**:
   **Universal `TreeLe G 4` law** (needs only a SINGLE `2`-set!):
   If `r1, r ∉ I`, `N_I(r1) = {a, b}` (`a ≠ b`), `(N_I(r)).card = 3`, and
   `(N_I(r) ∩ {a, b}).Nonempty`, then **`a ∈ N_I(r) ∧ b ∈ N_I(r)`**!

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4Star2Chain

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa3Tree4SetFamily
open ProofGen.Conjecture199.Kappa3Tree4Star3NoBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. No singleton edge `{x}—{y}` can attach to `{a, x}` (Module #391):**
`a — rz — rx — ry — y` would be an induced `P₅`! -/
theorem tree4_star2_no_singleton_chain_to_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {a x y rx ry rz : V}
    (haI : a ∈ I) (hyI : y ∈ I)
    (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y)
    (hrxI : rx ∉ I) (hryI : ry ∉ I) (hrzI : rz ∉ I)
    (hNx : I.filter (G.Adj rx) = {x})
    (hNy : I.filter (G.Adj ry) = {y})
    (hNz : I.filter (G.Adj rz) = {a, x}) :
    ¬ (G.Adj rx ry ∧ G.Adj rx rz) := by
  rintro ⟨hxy_e, hxz_e⟩
  have hzy_no : ¬ G.Adj ry rz :=
    tree4_star2_no_singleton_adj_pair htree hI hax hay.symm hxy.symm hryI hrzI hNy hNz
  have hrz_a : G.Adj rz a := (Finset.mem_filter.mp (by rw [hNz]; simp : a ∈ I.filter (G.Adj rz))).2
  have hry_y : G.Adj ry y := (Finset.mem_filter.mp (by rw [hNy]; simp : y ∈ I.filter (G.Adj ry))).2
  have hna_rx : ¬ G.Adj a rx := fun h => by
    have : a ∈ ({x} : Finset V) := by rw [← hNx]; exact Finset.mem_filter.mpr ⟨haI, h.symm⟩
    simp [hax] at this
  have hna_ry : ¬ G.Adj a ry := fun h => by
    have : a ∈ ({y} : Finset V) := by rw [← hNy]; exact Finset.mem_filter.mpr ⟨haI, h.symm⟩
    simp [hay] at this
  have hny_rz : ¬ G.Adj rz y := fun h => by
    have : y ∈ ({a, x} : Finset V) := by rw [← hNz]; exact Finset.mem_filter.mpr ⟨hyI, h⟩
    simp [hay.symm, hxy.symm] at this
  have hny_rx : ¬ G.Adj rx y := fun h => by
    have : y ∈ ({x} : Finset V) := by rw [← hNx]; exact Finset.mem_filter.mpr ⟨hyI, h⟩
    simp [hxy.symm] at this
  have hrx_ry_ne : rx ≠ ry := G.ne_of_adj hxy_e
  have hrx_rz_ne : rx ≠ rz := G.ne_of_adj hxz_e
  have hry_rz_ne : ry ≠ rz := fun h => by
    have hy_in : y ∈ ({a, x} : Finset V) := by
      rw [← hNz, ← h, hNy]; simp
    simp [hay.symm, hxy.symm] at hy_in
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

/-- **2. Universal Pair-in-Triple Law (Module #391):**
If `N_I(r1) = {a, b}` (`a ≠ b`), `|N_I(r)| = 3`, and `N_I(r)` hits `{a, b}`,
then `{a, b} ⊆ N_I(r)`! -/
theorem tree4_pair_subset_triple_of_hit {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {a b r1 r : V} (hab : a ≠ b)
    (hr1I : r1 ∉ I) (hrI : r ∉ I)
    (hN1 : I.filter (G.Adj r1) = {a, b})
    (hr_card : (I.filter (G.Adj r)).card = 3)
    (hhit : (I.filter (G.Adj r) ∩ {a, b}).Nonempty) :
    a ∈ I.filter (G.Adj r) ∧ b ∈ I.filter (G.Adj r) := by
  have h1_card : (I.filter (G.Adj r1)).card = 2 := by rw [hN1, Finset.card_pair hab]
  have hhit' : (I.filter (G.Adj r1) ∩ I.filter (G.Adj r)).Nonempty := by
    rw [hN1, Finset.inter_comm]; exact hhit
  rcases tree4_set_family_dichotomy htree hI hr1I hrI hhit' with hsub | hsub | ⟨_, hc1, hc2⟩
  · exact ⟨hsub (by rw [hN1]; simp), hsub (by rw [hN1]; simp)⟩
  · have hle := Finset.card_le_card hsub; omega
  · have hsub_eq := Finset.card_sdiff_add_card_inter (I.filter (G.Adj r)) (I.filter (G.Adj r1))
    have hsub_eq1 := Finset.card_sdiff_add_card_inter (I.filter (G.Adj r1)) (I.filter (G.Adj r))
    rw [Finset.inter_comm] at hsub_eq1
    omega

end ProofGen.Conjecture199.Kappa3Tree4Star2Chain
