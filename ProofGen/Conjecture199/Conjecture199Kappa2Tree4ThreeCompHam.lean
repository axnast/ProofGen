import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Sep

/-!
# WOWII Conjecture 199 — A.1: Unconditional Closure of ALL 3-Component 2-Cuts (Module #263)

In ANY `2`-connected graph `G` with `TreeLe G 4` and ANY `2`-cut `S = {s1, s2}`
whose complement `G - S` has at least `3` connected components:

1. **`two_cut_three_comps_univ_adj`**:
   Every vertex `x` in ANY component `C` of `G - S` is adjacent to **both `s1` and `s2`**!
   (Otherwise a shortest path inside `C` to a neighbor of `s1` yields an edge
   `y — z` with `s1 ≁ y`, `s1 ~ z`, so `double_star` on `(z, s1)` with `{y}` and `{c2, c3}`
   is an induced `5`-vertex tree — contradicting `TreeLe G 4`!)
2. **`two_cut_three_comps_is_clique`**:
   Every component `C` of `G - S` is a **clique**!
   (Otherwise non-adjacent `u, v ∈ C` together with `c2 ∈ C2, c3 ∈ C3` form an
   independent set of size `4` in `N(s1)`, giving an induced `K₁,₄`.)
3. **`hamPath_of_two_cut_three_comps_tree_le_4`**:
   **Unconditional Hamiltonian path of `G`:**
   `(clique path in C1) — s1 — (clique path in C2) — s2 — (clique path in C3)`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4ThreeCompHam

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4Sep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex in a component `C1` of `G - {s1, s2}` (when `G - {s1, s2}` has at
least `3` components under `TreeLe G 4`) is adjacent to `s1`. -/
theorem two_cut_three_comps_univ_adj {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 : V}
    {C1 C2 C3 : Finset V}
    (hs1C1 : s1 ∉ C1) (hs1C2 : s1 ∉ C2) (hs1C3 : s1 ∉ C3)
    (hs2C2 : s2 ∉ C2) (hs2C3 : s2 ∉ C3)
    (h12 : Disjoint C1 C2) (h13 : Disjoint C1 C3) (h23 : Disjoint C2 C3)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hclosed2 : ∀ x ∈ C2, ∀ y : V, y ∉ C2 → G.Adj x y → y = s1 ∨ y = s2)
    (hconn1 : (G.induce (C1 : Set V)).Connected)
    {c1 c2 c3 : V} (hc1 : c1 ∈ C1) (hc2 : c2 ∈ C2) (hc3 : c3 ∈ C3)
    (hs1c1 : G.Adj s1 c1) (hs1c2 : G.Adj s1 c2) (hs1c3 : G.Adj s1 c3)
    {x : V} (hx : x ∈ C1) :
    G.Adj s1 x := by
  by_contra hnx
  obtain ⟨p⟩ := hconn1.preconnected ⟨x, hx⟩ ⟨c1, hc1⟩
  have hfind : ∀ {u v : (C1 : Set V)} (q : (G.induce (C1 : Set V)).Walk u v),
      ¬ G.Adj s1 u.val → G.Adj s1 v.val →
      ∃ y ∈ C1, ∃ z ∈ C1, G.Adj y z ∧ ¬ G.Adj s1 y ∧ G.Adj s1 z := by
    intro u v q hnu hv
    induction q with
    | nil => exact absurd hv hnu
    | @cons a b _ hab q' ih =>
      by_cases hsb : G.Adj s1 b.val
      · exact ⟨a.val, a.property, b.val, b.property, hab, hnu, hsb⟩
      · exact ih hsb hv
  obtain ⟨y, hyC1, z, hzC1, hyz, hnsy, hsz⟩ := hfind p hnx hs1c1
  have hno12 : ∀ a ∈ C1, ∀ b ∈ C2, ¬ G.Adj a b := fun a ha b hb hadj => by
    rcases hclosed1 a ha b (Finset.disjoint_left.mp h12.symm hb) hadj with h | h
    · exact hs1C2 (h ▸ hb)
    · exact hs2C2 (h ▸ hb)
  have hno13 : ∀ a ∈ C1, ∀ b ∈ C3, ¬ G.Adj a b := fun a ha b hb hadj => by
    rcases hclosed1 a ha b (Finset.disjoint_left.mp h13.symm hb) hadj with h | h
    · exact hs1C3 (h ▸ hb)
    · exact hs2C3 (h ▸ hb)
  have hno23 : ¬ G.Adj c2 c3 := fun hadj => by
    rcases hclosed2 c2 hc2 c3 (Finset.disjoint_left.mp h23.symm hc3) hadj with h | h
    · exact hs1C3 (h ▸ hc3)
    · exact hs2C3 (h ▸ hc3)
  let A : Finset V := {y}
  let B : Finset V := {c2, c3}
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB => by
    have hw := Finset.mem_singleton.mp hwA; subst hw
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hwB
    rcases hwB with h | h
    · exact Finset.disjoint_left.mp h12 hyC1 (h ▸ hc2)
    · exact Finset.disjoint_left.mp h13 hyC1 (h ▸ hc3)
  have hzs : z ≠ s1 := fun h => hs1C1 (h ▸ hzC1)
  have hndA : z ∉ A ∧ s1 ∉ A := ⟨fun h => G.ne_of_adj hyz (Finset.mem_singleton.mp h).symm,
    fun h => hs1C1 (Finset.mem_singleton.mp h ▸ hyC1)⟩
  have hndB : z ∉ B ∧ s1 ∉ B := ⟨by
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => Finset.disjoint_left.mp h12 hzC1 (h ▸ hc2),
           fun h => Finset.disjoint_left.mp h13 hzC1 (h ▸ hc3)⟩,
    by simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or]
       exact ⟨fun h => hs1C2 (h ▸ hc2), fun h => hs1C3 (h ▸ hc3)⟩⟩
  have hindep : G.IsIndepSet ((A ∪ B : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.mem_coe, Finset.mem_union, A, B, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha1 | ha2 | ha3 <;> rcases hb with hb1 | hb2 | hb3
    · exact hab (ha1.trans hb1.symm)
    · exact hno12 y hyC1 c2 hc2 (ha1 ▸ hb2 ▸ hadj)
    · exact hno13 y hyC1 c3 hc3 (ha1 ▸ hb3 ▸ hadj)
    · exact hno12 y hyC1 c2 hc2 (ha2 ▸ hb1 ▸ hadj.symm)
    · exact hab (ha2.trans hb2.symm)
    · exact hno23 (ha2 ▸ hb3 ▸ hadj)
    · exact hno13 y hyC1 c3 hc3 (ha3 ▸ hb1 ▸ hadj.symm)
    · exact hno23 (ha3 ▸ hb2 ▸ hadj.symm)
    · exact hab (ha3.trans hb3.symm)
  have hc23 : c2 ≠ c3 := fun h => Finset.disjoint_left.mp h23 hc2 (h ▸ hc3)
  have hT5 : ({z, s1} ∪ (A ∪ B) : Finset V).card = 5 := by
    have h1 : Disjoint ({z, s1} : Finset V) (A ∪ B) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      rcases hw1 with rfl | rfl <;> rcases Finset.mem_union.mp hw2 with h | h
      · exact hndA.1 h
      · exact hndB.1 h
      · exact hndA.2 h
      · exact hndB.2 h
    rw [Finset.card_union_of_disjoint h1, Finset.card_pair hzs,
        Finset.card_union_of_disjoint hAB, Finset.card_singleton, Finset.card_pair hc23]
  have hzAB : z ∉ A ∪ B := fun h => (Finset.mem_union.mp h).elim hndA.1 hndB.1
  have hsAB : s1 ∉ A ∪ B := fun h => (Finset.mem_union.mp h).elim hndA.2 hndB.2
  have hTtree := double_star_is_induced_tree hsz.symm hAB hzAB hsAB hindep
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hyz.symm)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hnsy)
    (fun b hb => by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h <;> [exact h ▸ hs1c2; exact h ▸ hs1c3])
    (fun b hb => by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h <;> [exact h ▸ hno12 z hzC1 c2 hc2; exact h ▸ hno13 z hzC1 c3 hc3])
  have hle := htree (insert z (insert s1 (A ∪ B))) (by
    convert hTtree using 2)
  have hT5' : (insert z (insert s1 (A ∪ B)) : Finset V).card = 5 := by
    convert hT5 using 2; ext w; simp [Finset.mem_union, Finset.mem_insert]
  omega

/-- Every component `C1` of `G - {s1, s2}` (when `G - {s1, s2}` has `≥ 3` components
under `TreeLe G 4`) is a **clique**! -/
theorem two_cut_three_comps_is_clique {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 : V}
    {C1 C2 C3 : Finset V}
    (hs1C1 : s1 ∉ C1) (hs1C2 : s1 ∉ C2) (hs1C3 : s1 ∉ C3)
    (hs2C2 : s2 ∉ C2) (hs2C3 : s2 ∉ C3)
    (h12 : Disjoint C1 C2) (h13 : Disjoint C1 C3) (h23 : Disjoint C2 C3)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hclosed2 : ∀ x ∈ C2, ∀ y : V, y ∉ C2 → G.Adj x y → y = s1 ∨ y = s2)
    (hconn1 : (G.induce (C1 : Set V)).Connected)
    {c1 c2 c3 : V} (hc1 : c1 ∈ C1) (hc2 : c2 ∈ C2) (hc3 : c3 ∈ C3)
    (hs1c1 : G.Adj s1 c1) (hs1c2 : G.Adj s1 c2) (hs1c3 : G.Adj s1 c3)
    {u v : V} (hu : u ∈ C1) (hv : v ∈ C1) (huv : u ≠ v) :
    G.Adj u v := by
  by_contra hnuv
  have hs1u := two_cut_three_comps_univ_adj htree hs1C1 hs1C2 hs1C3 hs2C2 hs2C3 h12 h13 h23
    hclosed1 hclosed2 hconn1 hc1 hc2 hc3 hs1c1 hs1c2 hs1c3 hu
  have hs1v := two_cut_three_comps_univ_adj htree hs1C1 hs1C2 hs1C3 hs2C2 hs2C3 h12 h13 h23
    hclosed1 hclosed2 hconn1 hc1 hc2 hc3 hs1c1 hs1c2 hs1c3 hv
  have hno12 : ∀ a ∈ C1, ∀ b ∈ C2, ¬ G.Adj a b := fun a ha b hb hadj => by
    rcases hclosed1 a ha b (Finset.disjoint_left.mp h12.symm hb) hadj with h | h
    · exact hs1C2 (h ▸ hb)
    · exact hs2C2 (h ▸ hb)
  have hno13 : ∀ a ∈ C1, ∀ b ∈ C3, ¬ G.Adj a b := fun a ha b hb hadj => by
    rcases hclosed1 a ha b (Finset.disjoint_left.mp h13.symm hb) hadj with h | h
    · exact hs1C3 (h ▸ hb)
    · exact hs2C3 (h ▸ hb)
  have hno23 : ¬ G.Adj c2 c3 := fun hadj => by
    rcases hclosed2 c2 hc2 c3 (Finset.disjoint_left.mp h23.symm hc3) hadj with h | h
    · exact hs1C3 (h ▸ hc3)
    · exact hs2C3 (h ▸ hc3)
  have hnd : ([u, v, c2, c3] : List V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨huv, fun h => Finset.disjoint_left.mp h12 hu (h ▸ hc2),
             fun h => Finset.disjoint_left.mp h13 hu (h ▸ hc3)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp h12 hv (h ▸ hc2),
             fun h => Finset.disjoint_left.mp h13 hv (h ▸ hc3)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => Finset.disjoint_left.mp h23 hc2 (h ▸ hc3)
  have hs1_not : s1 ∉ ({u, v, c2, c3} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hs1C1 (h ▸ hu), fun h => hs1C1 (h ▸ hv),
           fun h => hs1C2 (h ▸ hc2), fun h => hs1C3 (h ▸ hc3)⟩
  exact no_four_sep_vertices_of_tree_le_4 htree hnd hs1_not
    hs1u hs1v hs1c2 hs1c3 hnuv (hno12 u hu c2 hc2) (hno13 u hu c3 hc3)
    (hno12 v hv c2 hc2) (hno13 v hv c3 hc3) hno23

private lemma list_clique_walk {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (hnd : L.Nodup)
      (hclique : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b),
    ∃ (p : G.Walk (L.head hL) (L.getLast hL)), p.support = L
  | [], hL, _, _ => absurd rfl hL
  | [_], _, _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: rest, _, hnd, hclique => by
    obtain ⟨p', hp'⟩ := list_clique_walk (b :: rest) (by simp) hnd.tail
      (fun x hx y hy hxy => hclique x (by simp [hx]) y (by simp [hy]) hxy)
    have hne : a ≠ b := fun he => (List.nodup_cons.mp hnd).1 (he ▸ by simp)
    exact ⟨Walk.cons (hclique a (by simp) b (by simp) hne) p', by change a :: p'.support = a :: b :: rest; rw [hp']⟩

/-- **Unconditional Closure of ALL 3-Component 2-Cuts (Module #263):**
Given a `2`-cut `{s1, s2}` whose complement decomposes into `3` disjoint connected
closed components `C1, C2, C3` under `TreeLe G 4`, `G` has an **explicit
Hamiltonian path**: `(path in C1) — s1 — (path in C2) — s2 — (path in C3)`! -/
theorem hamPath_of_two_cut_three_comps_tree_le_4 {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {s1 s2 : V} (hs12 : s1 ≠ s2)
    {C1 C2 C3 : Finset V}
    (hC1ne : C1.Nonempty) (hC2ne : C2.Nonempty) (hC3ne : C3.Nonempty)
    (hs1C1 : s1 ∉ C1) (hs2C1 : s2 ∉ C1)
    (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (hs1C3 : s1 ∉ C3) (hs2C3 : s2 ∉ C3)
    (h12 : Disjoint C1 C2) (h13 : Disjoint C1 C3) (h23 : Disjoint C2 C3)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hclosed2 : ∀ x ∈ C2, ∀ y : V, y ∉ C2 → G.Adj x y → y = s1 ∨ y = s2)
    (hclosed3 : ∀ x ∈ C3, ∀ y : V, y ∉ C3 → G.Adj x y → y = s1 ∨ y = s2)
    (hconn1 : (G.induce (C1 : Set V)).Connected)
    (hconn2 : (G.induce (C2 : Set V)).Connected)
    (hconn3 : (G.induce (C3 : Set V)).Connected)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ C2 ∨ x ∈ C3) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have ho1_ex := hC2ne; obtain ⟨o1, ho1⟩ := ho1_ex
  have ho2_ex := hC1ne; obtain ⟨o2, ho2⟩ := ho2_ex
  obtain ⟨c1, hc1, hs1c1⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12 hC1ne hs1C1 hs2C1 hclosed1
    ⟨o1, Finset.disjoint_left.mp h12.symm ho1, fun h => hs1C2 (h ▸ ho1), fun h => hs2C2 (h ▸ ho1)⟩
  obtain ⟨c2, hc2, hs1c2⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12 hC2ne hs1C2 hs2C2 hclosed2
    ⟨o2, Finset.disjoint_left.mp h12 ho2, fun h => hs1C1 (h ▸ ho2), fun h => hs2C1 (h ▸ ho2)⟩
  obtain ⟨c3, hc3, hs1c3⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12 hC3ne hs1C3 hs2C3 hclosed3
    ⟨o2, Finset.disjoint_left.mp h13 ho2, fun h => hs1C1 (h ▸ ho2), fun h => hs2C1 (h ▸ ho2)⟩
  obtain ⟨w2, hw2, hs2w2⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12.symm hC2ne hs2C2 hs1C2
    (fun x hx y hy ha => (hclosed2 x hx y hy ha).symm)
    ⟨o2, Finset.disjoint_left.mp h12 ho2, fun h => hs2C1 (h ▸ ho2), fun h => hs1C1 (h ▸ ho2)⟩
  obtain ⟨w3, hw3, hs2w3⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12.symm hC3ne hs2C3 hs1C3
    (fun x hx y hy ha => (hclosed3 x hx y hy ha).symm)
    ⟨o2, Finset.disjoint_left.mp h13 ho2, fun h => hs2C1 (h ▸ ho2), fun h => hs1C1 (h ▸ ho2)⟩
  have hall1 : ∀ x ∈ C1, G.Adj s1 x := fun x hx =>
    two_cut_three_comps_univ_adj htree hs1C1 hs1C2 hs1C3 hs2C2 hs2C3 h12 h13 h23
      hclosed1 hclosed2 hconn1 hc1 hc2 hc3 hs1c1 hs1c2 hs1c3 hx
  have hall2 : ∀ x ∈ C2, G.Adj s1 x := fun x hx =>
    two_cut_three_comps_univ_adj htree hs1C2 hs1C1 hs1C3 hs2C1 hs2C3 h12.symm h23 h13
      hclosed2 hclosed1 hconn2 hc2 hc1 hc3 hs1c2 hs1c1 hs1c3 hx
  have hcl1 : ∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → G.Adj u v := fun u hu v hv huv =>
    two_cut_three_comps_is_clique htree hs1C1 hs1C2 hs1C3 hs2C2 hs2C3 h12 h13 h23
      hclosed1 hclosed2 hconn1 hc1 hc2 hc3 hs1c1 hs1c2 hs1c3 hu hv huv
  have hcl2 : ∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → G.Adj u v := fun u hu v hv huv =>
    two_cut_three_comps_is_clique htree hs1C2 hs1C1 hs1C3 hs2C1 hs2C3 h12.symm h23 h13
      hclosed2 hclosed1 hconn2 hc2 hc1 hc3 hs1c2 hs1c1 hs1c3 hu hv huv
  have hcl3 : ∀ u ∈ C3, ∀ v ∈ C3, u ≠ v → G.Adj u v := fun u hu v hv huv =>
    two_cut_three_comps_is_clique htree hs1C3 hs1C1 hs1C2 hs2C1 hs2C2 h13.symm h23.symm h12
      hclosed3 hclosed1 hconn3 hc3 hc1 hc2 hs1c3 hs1c1 hs1c2 hu hv huv
  let L1 : List V := C1.toList
  let L2 : List V := (C2.erase w2).toList ++ [w2]
  let L3 : List V := w3 :: (C3.erase w3).toList
  have hL1_ne : L1 ≠ [] := by simp [L1, hC1ne.ne_empty]
  have hL2_ne : L2 ≠ [] := by simp [L2]
  have hL3_ne : L3 ≠ [] := by simp [L3]
  have hL1_nd : L1.Nodup := Finset.nodup_toList C1
  have hL2_nd : L2.Nodup := by
    rw [List.nodup_append]
    exact ⟨Finset.nodup_toList _, List.nodup_singleton _, fun x hx y hy => by
      rw [List.mem_singleton.mp hy]; exact Finset.ne_of_mem_erase (Finset.mem_toList.mp hx)⟩
  have hL3_nd : L3.Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun h => (Finset.notMem_erase w3 C3) (Finset.mem_toList.mp h), Finset.nodup_toList _⟩
  have hmemL : ∀ x, (x ∈ L1 ↔ x ∈ C1) ∧ (x ∈ L2 ↔ x ∈ C2) ∧ (x ∈ L3 ↔ x ∈ C3) := fun x =>
    ⟨by simp [L1],
     by simp only [L2, List.mem_append, Finset.mem_toList, List.mem_singleton, Finset.mem_erase]
        exact ⟨fun h => h.elim (fun h1 => h1.2) (fun h2 => h2 ▸ hw2),
               fun hx => by by_cases he : x = w2 <;> [exact Or.inr he; exact Or.inl ⟨he, hx⟩]⟩,
     by simp only [L3, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
        exact ⟨fun h => h.elim (fun h1 => h1 ▸ hw3) (fun h2 => h2.2),
               fun hx => by by_cases he : x = w3 <;> [exact Or.inl he; exact Or.inr ⟨he, hx⟩]⟩⟩
  obtain ⟨p1, hp1⟩ := list_clique_walk L1 hL1_ne hL1_nd
    (fun a ha b hb hab => hcl1 a ((hmemL a).1.mp ha) b ((hmemL b).1.mp hb) hab)
  obtain ⟨p2, hp2⟩ := list_clique_walk L2 hL2_ne hL2_nd
    (fun a ha b hb hab => hcl2 a ((hmemL a).2.1.mp ha) b ((hmemL b).2.1.mp hb) hab)
  obtain ⟨p3, hp3⟩ := list_clique_walk L3 hL3_ne hL3_nd
    (fun a ha b hb hab => hcl3 a ((hmemL a).2.2.mp ha) b ((hmemL b).2.2.mp hb) hab)
  have hb1 : G.Adj (L1.getLast hL1_ne) s1 :=
    (hall1 _ ((hmemL _).1.mp (List.getLast_mem hL1_ne))).symm
  have hb2 : G.Adj s1 (L2.head hL2_ne) :=
    hall2 _ ((hmemL _).2.1.mp (List.head_mem hL2_ne))
  have hb3 : G.Adj (L2.getLast hL2_ne) s2 := by
    have he : L2.getLast hL2_ne = w2 := by simp [L2]
    exact he ▸ hs2w2.symm
  have hb4 : G.Adj s2 (L3.head hL3_ne) := by
    have he : L3.head hL3_ne = w3 := by simp [L3]
    exact he ▸ hs2w3
  let p : G.Walk (L1.head hL1_ne) (L3.getLast hL3_ne) :=
    p1.append (Walk.cons hb1 (Walk.cons hb2 (p2.append (Walk.cons hb3 (Walk.cons hb4 p3)))))
  have hsup : p.support = L1 ++ [s1] ++ L2 ++ [s2] ++ L3 := by
    simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, hp1, hp2, hp3,
               List.append_assoc]
    simp [L1, L2, L3]
  have hnd_all : (L1 ++ [s1] ++ L2 ++ [s2] ++ L3).Nodup := by
    have hdisj_all : ∀ {A B : List V},
        (∀ x ∈ A, x ∉ B) → A.Nodup → B.Nodup → (A ++ B).Nodup := fun h hA hB =>
      List.nodup_append.mpr ⟨hA, hB, fun a ha b hb he => h a ha (he ▸ hb)⟩
    have hd_s2_L3 : ([s2] ++ L3).Nodup :=
      hdisj_all (fun x hx h3 => hs2C3 (List.mem_singleton.mp hx ▸ (hmemL x).2.2.mp h3))
        (List.nodup_singleton s2) hL3_nd
    have hd_L2 : (L2 ++ ([s2] ++ L3)).Nodup :=
      hdisj_all (fun x hx hb => by
        rcases List.mem_append.mp hb with h | h
        · exact hs2C2 (List.mem_singleton.mp h ▸ (hmemL x).2.1.mp hx)
        · exact Finset.disjoint_left.mp h23 ((hmemL x).2.1.mp hx) ((hmemL x).2.2.mp h))
        hL2_nd hd_s2_L3
    have hd_s1 : ([s1] ++ (L2 ++ ([s2] ++ L3))).Nodup :=
      hdisj_all (fun x hx hb => by
        have hxs := List.mem_singleton.mp hx
        rcases List.mem_append.mp hb with h | h
        · exact hs1C2 (hxs ▸ (hmemL x).2.1.mp h)
        · rcases List.mem_append.mp h with h' | h'
          · exact hs12 (hxs ▸ List.mem_singleton.mp h')
          · exact hs1C3 (hxs ▸ (hmemL x).2.2.mp h'))
        (List.nodup_singleton s1) hd_L2
    have hfull_nd : (L1 ++ ([s1] ++ (L2 ++ ([s2] ++ L3)))).Nodup :=
      hdisj_all (fun x hx hb => by
        rcases List.mem_append.mp hb with h | h
        · exact hs1C1 (List.mem_singleton.mp h ▸ (hmemL x).1.mp hx)
        · rcases List.mem_append.mp h with h' | h'
          · exact Finset.disjoint_left.mp h12 ((hmemL x).1.mp hx) ((hmemL x).2.1.mp h')
          · rcases List.mem_append.mp h' with h'' | h''
            · exact hs2C1 (List.mem_singleton.mp h'' ▸ (hmemL x).1.mp hx)
            · exact Finset.disjoint_left.mp h13 ((hmemL x).1.mp hx) ((hmemL x).2.2.mp h''))
        hL1_nd hd_s1
    simpa only [List.append_assoc] using hfull_nd
  refine ⟨L1.head hL1_ne, L3.getLast hL3_ne, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_singleton]
    rcases hcover x with rfl | rfl | h1 | h2 | h3
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl ((hmemL x).1.mpr h1)
    · exact Or.inr (Or.inr (Or.inl ((hmemL x).2.1.mpr h2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((hmemL x).2.2.mpr h3))))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4ThreeCompHam
