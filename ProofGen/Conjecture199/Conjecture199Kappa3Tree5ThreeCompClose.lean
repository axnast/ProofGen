import ProofGen.Conjecture199.Conjecture199Kappa3Tree5ThreeCompDom

/-!
# WOWII Conjecture 199 — A.2: Unconditional Closure of All-Dominated `(3, 3)`-Cuts (Module #305)

Unites **Module #291** (`hamPath_of_three_cut_three_comps_paths`) and
**Module #303** (`three_cut_three_comps_traceable_of_dom`) into a single
unconditional closure theorem:

**`hamPath_of_three_cut_three_comps_all_dom`**:
In ANY graph `G` with `TreeLe G 5` and a `(3, 3)`-cut `{s1, s2, s3}` separating
`G` into `3` nonempty connected components `C1, C2, C3`:
if **each `s_i` dominates ALL of `C_i` and `C_{i+1}` (and hits the remaining
component)**, then every `C_i` is unconditionally traceable (no clique
assumption needed!) and **`p1 — s1 — p2 — s2 — p3 — s3`** is an **explicit,
100% unconditional Hamiltonian path of ALL of `G`!!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5ThreeCompClose

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa3Tree5ThreeComp
open ProofGen.Conjecture199.Kappa3Tree5ThreeCompDom

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **100% Unconditional Closure of All-Dominated `(3, 3)`-Cuts (Module #305):**
No clique assumption is needed on `C1, C2, C3` — domination + `TreeLe G 5`
forces `α(G[C_i]) ≤ 2` (by **#303**), yielding spanning paths `p1, p2, p3`
which splice directly into **`p1 — s1 — p2 — s2 — p3 — s3`** (by **#291**)! -/
theorem hamPath_of_three_cut_three_comps_all_dom {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {s1 s2 s3 : V} (hs12 : s1 ≠ s2) (hs13 : s1 ≠ s3) (hs23 : s2 ≠ s3)
    {C1 C2 C3 : Finset V}
    (h1ne : C1.Nonempty) (h2ne : C2.Nonempty) (h3ne : C3.Nonempty)
    (h1conn : (G.induce (C1 : Set V)).Connected)
    (h2conn : (G.induce (C2 : Set V)).Connected)
    (h3conn : (G.induce (C3 : Set V)).Connected)
    (hd12 : Disjoint C1 C2) (hd13 : Disjoint C1 C3) (hd23 : Disjoint C2 C3)
    (hsn1 : s1 ∉ C1 ∧ s2 ∉ C1 ∧ s3 ∉ C1)
    (hsn2 : s1 ∉ C2 ∧ s2 ∉ C2 ∧ s3 ∉ C2)
    (hsn3 : s1 ∉ C3 ∧ s2 ∉ C3 ∧ s3 ∉ C3)
    (hno12 : ∀ x ∈ C1, ∀ y ∈ C2, ¬ G.Adj x y)
    (hno13 : ∀ x ∈ C1, ∀ y ∈ C3, ¬ G.Adj x y)
    (hno23 : ∀ x ∈ C2, ∀ y ∈ C3, ¬ G.Adj x y)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = s3 ∨ x ∈ C1 ∨ x ∈ C2 ∨ x ∈ C3)
    (hdom11 : ∀ x ∈ C1, G.Adj s1 x)
    (hdom12 : ∀ x ∈ C2, G.Adj s1 x)
    (hdom22 : ∀ x ∈ C2, G.Adj s2 x)
    (hdom23 : ∀ x ∈ C3, G.Adj s2 x)
    (hdom33 : ∀ x ∈ C3, G.Adj s3 x)
    (hdom31 : ∀ x ∈ C1, G.Adj s3 x)
    {c1 c2 c3 : V} (hc1 : c1 ∈ C1) (hc2 : c2 ∈ C2) (hc3 : c3 ∈ C3)
    (hs1c3 : G.Adj s1 c3) (hs2c1 : G.Adj s2 c1) (hs3c2 : G.Adj s3 c2) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  have hc2_n1 : c2 ∉ C1 := fun h => Finset.disjoint_left.mp hd12 h hc2
  have hc3_n1 : c3 ∉ C1 := fun h => Finset.disjoint_left.mp hd13 h hc3
  have hc1_n2 : c1 ∉ C2 := fun h => Finset.disjoint_left.mp hd12 hc1 h
  have hc3_n2 : c3 ∉ C2 := fun h => Finset.disjoint_left.mp hd23 h hc3
  have hc1_n3 : c1 ∉ C3 := fun h => Finset.disjoint_left.mp hd13 hc1 h
  have hc2_n3 : c2 ∉ C3 := fun h => Finset.disjoint_left.mp hd23 hc2 h
  obtain ⟨a1, a2, p1, hnd1, hm1, hcov1⟩ :=
    three_cut_three_comps_traceable_of_dom htree h1ne h1conn
      hsn1.1 hc2_n1 hc3_n1
      (fun h => hsn2.1 (h ▸ hc2)) (fun h => hsn3.1 (h ▸ hc3))
      (fun h => Finset.disjoint_left.mp hd23 hc2 (h ▸ hc3))
      (hdom12 c2 hc2) hs1c3 (hno23 c2 hc2 c3 hc3)
      hdom11 (fun x hx => hno12 x hx c2 hc2) (fun x hx => hno13 x hx c3 hc3)
  obtain ⟨b1, b2, p2, hnd2, hm2, hcov2⟩ :=
    three_cut_three_comps_traceable_of_dom htree h2ne h2conn
      hsn2.2.1 hc1_n2 hc3_n2
      (fun h => hsn1.2.1 (h ▸ hc1)) (fun h => hsn3.2.1 (h ▸ hc3))
      (fun h => Finset.disjoint_left.mp hd13 hc1 (h ▸ hc3))
      hs2c1 (hdom23 c3 hc3) (hno13 c1 hc1 c3 hc3)
      hdom22 (fun x hx h => hno12 c1 hc1 x hx h.symm) (fun x hx => hno23 x hx c3 hc3)
  obtain ⟨d1, d2, p3, hnd3, hm3, hcov3⟩ :=
    three_cut_three_comps_traceable_of_dom htree h3ne h3conn
      hsn3.2.2 hc1_n3 hc2_n3
      (fun h => hsn1.2.2 (h ▸ hc1)) (fun h => hsn2.2.2 (h ▸ hc2))
      (fun h => Finset.disjoint_left.mp hd12 hc1 (h ▸ hc2))
      (hdom31 c1 hc1) hs3c2 (hno12 c1 hc1 c2 hc2)
      hdom33 (fun x hx h => hno13 c1 hc1 x hx h.symm) (fun x hx h => hno23 c2 hc2 x hx h.symm)
  exact hamPath_of_three_cut_three_comps_paths hs12 hs13 hs23
    hd12 hd13 hd23 hsn1 hsn2 hsn3 hcover
    p1 p2 p3 hnd1 hnd2 hnd3 hm1 hm2 hm3 hcov1 hcov2 hcov3
    (hdom11 a2 (hm1 a2 p1.end_mem_support)).symm
    (hdom12 b1 (hm2 b1 p2.start_mem_support))
    (hdom22 b2 (hm2 b2 p2.end_mem_support)).symm
    (hdom23 d1 (hm3 d1 p3.start_mem_support))
    (hdom33 d2 (hm3 d2 p3.end_mem_support)).symm

end ProofGen.Conjecture199.Kappa3Tree5ThreeCompClose
