import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Sep

/-!
# WOWII Conjecture 199 — A.1: `κ = 2, tree(G) ≤ 4` Three-Component `P₅` Obstructions (Module #255)

Unconditional structural constraints for any `2`-cut `S = {s1, s2}` in a
`2`-connected graph `G` with `TreeLe G 4` whose complement `G - S` splits into
`3` pairwise disjoint, pairwise anticomplete nonempty closed sets `C0, C1, C2`
(using #253 `Kappa2Tree4Core` and #254 `Kappa2Tree4Sep`, zero `sorry`, zero
custom axioms):

1. **`two_cut_three_comps_nonadj_p5_kill`**:
   If `s1 ≁ s2`, `d0 ∈ C0` (`s2 ~ d0, s1 ≁ d0`), `c0 ∈ C0` (`s1 ~ c0, s2 ≁ c0`),
   `d0 ~ c0`, and `c1 ∈ C1` (`s1 ~ c1`), then **`G.Adj s2 c1`** (else
   `s2 - d0 - c0 - s1 - c1` is an induced `P₅`, contradicting `TreeLe G 4`).
2. **`two_cut_three_comps_nbr_clique_both`**:
   For every `i : Fin 3`, both `N(s1) ∩ C i` and `N(s2) ∩ C i` are **cliques**.
3. **`two_cut_three_comps_double_star_nonadj_s12`**:
   If `s1 ~ s2`, `A1 ⊆ C0` is complete to `s1` and anticomplete to `s2`, and
   `A2 ⊆ C1` is complete to `s2` and anticomplete to `s1`, then
   **`A1.card + A2.card ≤ 2`** (direct double-star bound from #253).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4ThreeComp

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4Sep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under `TreeLe G 4`, in a `3`-component `2`-cut with `s1 ≁ s2`, any private
adjacent pair `d0 ~ c0` in `C0` (`s2 ~ d0, s1 ≁ d0`, `s1 ~ c0, s2 ≁ c0`)
forces `s2` to be adjacent to **every** neighbor `c1 ∈ C1` of `s1`! -/
theorem two_cut_three_comps_nonadj_p5_kill {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 : V} (hs12 : s1 ≠ s2) (hn12 : ¬ G.Adj s1 s2)
    {C0 C1 : Finset V} (hdisj01 : Disjoint C0 C1)
    (hs1_0 : s1 ∉ C0) (hs2_0 : s2 ∉ C0)
    (hs1_1 : s1 ∉ C1) (hs2_1 : s2 ∉ C1)
    (hno01 : ∀ x ∈ C0, ∀ y ∈ C1, ¬ G.Adj x y)
    {d0 c0 c1 : V}
    (hd0 : d0 ∈ C0) (hc0 : c0 ∈ C0) (hc1 : c1 ∈ C1)
    (hs2d0 : G.Adj s2 d0) (hns1d0 : ¬ G.Adj s1 d0)
    (hs1c0 : G.Adj s1 c0) (hns2c0 : ¬ G.Adj s2 c0)
    (hd0c0 : G.Adj d0 c0) (hs1c1 : G.Adj s1 c1) :
    G.Adj s2 c1 := by
  by_contra hns2c1
  have hne_dc : d0 ≠ c0 := G.ne_of_adj hd0c0
  have hne_d0c1 : d0 ≠ c1 := fun h => Finset.disjoint_left.mp hdisj01 hd0 (h ▸ hc1)
  have hne_c0c1 : c0 ≠ c1 := fun h => Finset.disjoint_left.mp hdisj01 hc0 (h ▸ hc1)
  have hnd : ([s2, d0, c0, s1, c1] : List V).Nodup := by
    simp [hs12.symm, hne_dc, hne_d0c1, hne_c0c1,
          show s2 ≠ d0 from fun h => hs2_0 (h ▸ hd0),
          show s2 ≠ c0 from fun h => hs2_0 (h ▸ hc0),
          show s2 ≠ c1 from fun h => hs2_1 (h ▸ hc1),
          show d0 ≠ s1 from fun h => hs1_0 (h ▸ hd0),
          show c0 ≠ s1 from fun h => hs1_0 (h ▸ hc0),
          show s1 ≠ c1 from fun h => hs1_1 (h ▸ hc1)]
  exact no_induced_p5_of_tree_le_4 htree hs2d0 hd0c0 hs1c0.symm hs1c1
    hns2c0 (fun h => hn12 h.symm) hns2c1 (fun h => hns1d0 h.symm)
    (hno01 d0 hd0 c1 hc1) (hno01 c0 hc0 c1 hc1) hnd

/-- Under `κ(G) = 2` and `TreeLe G 4`, in any `3`-component `2`-cut `S = {s1, s2}`,
both `N(s1) ∩ C i` and `N(s2) ∩ C i` are **cliques** for every `i : Fin 3`. -/
theorem two_cut_three_comps_nbr_clique_both {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {s1 s2 : V} (hs12 : s1 ≠ s2)
    (C : Fin 3 → Finset V)
    (hne : ∀ i, (C i).Nonempty)
    (hs1 : ∀ i, s1 ∉ C i) (hs2 : ∀ i, s2 ∉ C i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hclosed : ∀ i, ∀ x ∈ C i, ∀ y : V, y ∉ C i → G.Adj x y → y = s1 ∨ y = s2)
    (i : Fin 3) :
    (∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → G.Adj s1 x → G.Adj s1 y → G.Adj x y) ∧
    (∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → G.Adj s2 x → G.Adj s2 y → G.Adj x y) := by
  let j : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let k : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [j] at this; omega
  have hik : i ≠ k := fun h => by have := congrArg Fin.val h; dsimp only [k] at this; omega
  have hjk : j ≠ k := fun h => by have := congrArg Fin.val h; dsimp only [j, k] at this; omega
  have hno_ab : ∀ a b : Fin 3, a ≠ b → ∀ x ∈ C a, ∀ y ∈ C b, ¬ G.Adj x y :=
    fun a b hab x hx y hy hadj => by
      have hynot : y ∉ C a := fun h => Finset.disjoint_left.mp (hdisj a b hab) h hy
      rcases hclosed a x hx y hynot hadj with rfl | rfl
      · exact hs1 b hy
      · exact hs2 b hy
  have hpick1 : ∀ a : Fin 3, ∃ x ∈ C a, G.Adj s1 x := fun a => by
    let b : Fin 3 := ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [b] at this; omega
    obtain ⟨w, hw⟩ := hne b
    exact two_cut_vertex_has_nbr_in_comp hG hκ2 hs12 (hne a) (hs1 a) (hs2 a) (hclosed a)
      ⟨w, fun h => Finset.disjoint_left.mp (hdisj a b hab) h hw,
       fun h => hs1 b (h ▸ hw), fun h => hs2 b (h ▸ hw)⟩
  have hpick2 : ∀ a : Fin 3, ∃ x ∈ C a, G.Adj s2 x := fun a => by
    let b : Fin 3 := ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [b] at this; omega
    obtain ⟨w, hw⟩ := hne b
    exact two_cut_vertex_has_nbr_in_comp hG hκ2 hs12.symm (hne a) (hs2 a) (hs1 a)
      (fun x hx y hy hadj => (hclosed a x hx y hy hadj).symm)
      ⟨w, fun h => Finset.disjoint_left.mp (hdisj a b hab) h hw,
       fun h => hs2 b (h ▸ hw), fun h => hs1 b (h ▸ hw)⟩
  obtain ⟨c1j, hc1j, ha1j⟩ := hpick1 j
  obtain ⟨c1k, hc1k, ha1k⟩ := hpick1 k
  obtain ⟨c2j, hc2j, ha2j⟩ := hpick2 j
  obtain ⟨c2k, hc2k, ha2k⟩ := hpick2 k
  exact ⟨fun x hx y hy hxy hax hay =>
      two_cut_three_comps_clique_nbrs htree (hs1 i) (hs1 j) (hs1 k) hc1j hc1k
        (hdisj i j hij) (hdisj i k hik) (hdisj j k hjk)
        (hno_ab i j hij) (hno_ab i k hik) (hno_ab j k hjk) ha1j ha1k hx hy hxy hax hay,
    fun x hx y hy hxy hax hay =>
      two_cut_three_comps_clique_nbrs htree (hs2 i) (hs2 j) (hs2 k) hc2j hc2k
        (hdisj i j hij) (hdisj i k hik) (hdisj j k hjk)
        (hno_ab i j hij) (hno_ab i k hik) (hno_ab j k hjk) ha2j ha2k hx hy hxy hax hay⟩

/-- Under `TreeLe G 4`, if `s1 ~ s2` and `A1 ⊆ C0` (private to `s1`), `A2 ⊆ C1`
(private to `s2`) sit in two disjoint anticomplete components, then
`A1.card + A2.card ≤ 2`. -/
theorem two_cut_three_comps_double_star_priv_le_two {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 : V} (hs12 : G.Adj s1 s2)
    {C0 C1 A1 A2 : Finset V}
    (hdisj01 : Disjoint C0 C1)
    (hs1_0 : s1 ∉ C0) (hs2_0 : s2 ∉ C0)
    (hs1_1 : s1 ∉ C1) (hs2_1 : s2 ∉ C1)
    (hno01 : ∀ x ∈ C0, ∀ y ∈ C1, ¬ G.Adj x y)
    (hA1sub : A1 ⊆ C0) (hA2sub : A2 ⊆ C1)
    (hA1_indep : G.IsIndepSet (A1 : Set V)) (hA2_indep : G.IsIndepSet (A2 : Set V))
    (hA1_s1 : ∀ a ∈ A1, G.Adj s1 a) (hA1_no_s2 : ∀ a ∈ A1, ¬ G.Adj s2 a)
    (hA2_s2 : ∀ a ∈ A2, G.Adj s2 a) (hA2_no_s1 : ∀ a ∈ A2, ¬ G.Adj s1 a) :
    A1.card + A2.card ≤ 2 := by
  have hdisjA : Disjoint A1 A2 := hdisj01.mono hA1sub hA2sub
  have hs1_not : s1 ∉ A1 ∪ A2 := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hs1_0 (hA1sub h1)
    · exact hs1_1 (hA2sub h2)
  have hs2_not : s2 ∉ A1 ∪ A2 := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hs2_0 (hA1sub h1)
    · exact hs2_1 (hA2sub h2)
  have hI_indep : G.IsIndepSet ((A1 ∪ A2 : Finset V) : Set V) := by
    intro x hx y hy hxy hadj
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact hA1_indep hx1 hy1 hxy hadj
    · exact hno01 x (hA1sub hx1) y (hA2sub hy2) hadj
    · exact hno01 y (hA1sub hy1) x (hA2sub hx2) hadj.symm
    · exact hA2_indep hx2 hy2 hxy hadj
  exact double_star_priv_le_two_of_tree_le_4 htree hs12 hdisjA hs1_not hs2_not
    hI_indep hA1_s1 hA1_no_s2 hA2_s2 hA2_no_s1

end ProofGen.Conjecture199.Kappa2Tree4ThreeComp
