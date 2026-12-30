import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompOpp

/-!
# WOWII Conjecture 199 — A.1: Same-Side Domination 2-Cut Clique Law (Module #267)

In ANY `2`-connected graph `G` with `TreeLe G 4` and ANY `2`-cut `S = {s1, s2}`
decomposing `G - S` into `2` disjoint connected closed components `C1, C2`:

1. **`two_cut_two_comps_clique_of_dom_and_nondom`**:
   If `s1` dominates ALL of `C1`, hits `C2`, and does NOT dominate ALL of `C2`,
   then **`C1` is a CLIQUE**!
   (Otherwise an edge `y — z` in `C2` with `s1 ≁ y, s1 ~ z` and two non-adjacent
   vertices `a, b ∈ C1` give an induced `5`-vertex fork tree on `(z, s1)` with
   `{y}` and `{a, b}` — contradicting `TreeLe G 4`!)
2. **`two_cut_two_comps_dichotomy`**:
   Unites **#265**, **#266**, and **#267**: for EVERY `2`-cut `{s1, s2}` with `2`
   disjoint connected closed components `C1, C2` under `TreeLe G 4`, **EITHER**:
   - `G` admits an **explicit Hamiltonian path** (opposite domination, #266), **OR**
   - one of the two components (say `C1`) is a **clique universally adjacent to BOTH
     `s1` and `s2`**, while **neither** `s1` nor `s2` dominates the other component!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompSame

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Sep
open ProofGen.Conjecture199.Kappa2Tree4TwoComp
open ProofGen.Conjecture199.Kappa2Tree4TwoCompOpp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `s1` dominates ALL of `C1`, hits `C2`, and does NOT dominate ALL of `C2`
(where `C1, C2` are disjoint connected closed components of `G - {s1, s2}` under
`TreeLe G 4`), then **`C1` is a clique**! -/
theorem two_cut_two_comps_clique_of_dom_and_nondom {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 : V}
    {C1 C2 : Finset V}
    (hs1C1 : s1 ∉ C1) (hs1C2 : s1 ∉ C2)
    (hs2C2 : s2 ∉ C2)
    (h12 : Disjoint C1 C2)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hconn2 : (G.induce (C2 : Set V)).Connected)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x)
    {c2 : V} (hc2 : c2 ∈ C2) (hs1c2 : G.Adj s1 c2)
    (hnondom2 : ∃ x ∈ C2, ¬ G.Adj s1 x)
    {a b : V} (ha : a ∈ C1) (hb : b ∈ C1) (hab : a ≠ b) :
    G.Adj a b := by
  by_contra hnab
  obtain ⟨x2, hx2, hnx2⟩ := hnondom2
  obtain ⟨p⟩ := hconn2.preconnected ⟨x2, hx2⟩ ⟨c2, hc2⟩
  have hfind : ∀ {u v : (C2 : Set V)} (q : (G.induce (C2 : Set V)).Walk u v),
      ¬ G.Adj s1 u.val → G.Adj s1 v.val →
      ∃ y ∈ C2, ∃ z ∈ C2, G.Adj y z ∧ ¬ G.Adj s1 y ∧ G.Adj s1 z := by
    intro u v q hnu hv
    induction q with
    | nil => exact absurd hv hnu
    | @cons u' v' _ huv q' ih =>
      by_cases hsv : G.Adj s1 v'.val
      · exact ⟨u'.val, u'.property, v'.val, v'.property, huv, hnu, hsv⟩
      · exact ih hsv hv
  obtain ⟨y, hyC2, z, hzC2, hyz, hnsy, hsz⟩ := hfind p hnx2 hs1c2
  have hno12 : ∀ u ∈ C1, ∀ v ∈ C2, ¬ G.Adj u v := fun u hu v hv hadj => by
    rcases hclosed1 u hu v (Finset.disjoint_left.mp h12.symm hv) hadj with h | h
    · exact hs1C2 (h ▸ hv)
    · exact hs2C2 (h ▸ hv)
  let A : Finset V := {y}
  let B : Finset V := {a, b}
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB => by
    have hw := Finset.mem_singleton.mp hwA
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hwB
    rcases hwB with h | h
    · exact Finset.disjoint_left.mp h12 (h ▸ ha) (hw ▸ hyC2)
    · exact Finset.disjoint_left.mp h12 (h ▸ hb) (hw ▸ hyC2)
  have hzs : z ≠ s1 := fun h => hs1C2 (h ▸ hzC2)
  have hzAB : z ∉ A ∪ B := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact G.ne_of_adj hyz (Finset.mem_singleton.mp h1).symm
    · simp only [B, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h' | h'
      · exact Finset.disjoint_left.mp h12 (h' ▸ ha) hzC2
      · exact Finset.disjoint_left.mp h12 (h' ▸ hb) hzC2
  have hsAB : s1 ∉ A ∪ B := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hs1C2 (Finset.mem_singleton.mp h1 ▸ hyC2)
    · simp only [B, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h' | h'
      · exact hs1C1 (h' ▸ ha)
      · exact hs1C1 (h' ▸ hb)
  have hindep : G.IsIndepSet ((A ∪ B : Finset V) : Set V) := by
    intro u hu v hv huv hadj
    simp only [Finset.mem_coe, Finset.mem_union, A, B, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu1 | hu2 | hu3 <;> rcases hv with hv1 | hv2 | hv3
    · exact huv (hu1.trans hv1.symm)
    · exact hno12 a ha y hyC2 (hu1 ▸ hv2 ▸ hadj.symm)
    · exact hno12 b hb y hyC2 (hu1 ▸ hv3 ▸ hadj.symm)
    · exact hno12 a ha y hyC2 (hu2 ▸ hv1 ▸ hadj)
    · exact huv (hu2.trans hv2.symm)
    · exact hnab (hu2 ▸ hv3 ▸ hadj)
    · exact hno12 b hb y hyC2 (hu3 ▸ hv1 ▸ hadj)
    · exact hnab (hu3 ▸ hv2 ▸ hadj.symm)
    · exact huv (hu3.trans hv3.symm)
  have hTtree := double_star_is_induced_tree hsz.symm hAB hzAB hsAB hindep
    (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hyz.symm)
    (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hnsy)
    (fun v hv => by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h <;> [exact h ▸ hdom1 a ha; exact h ▸ hdom1 b hb])
    (fun v hv => by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h <;> [exact h ▸ fun hd => hno12 a ha z hzC2 hd.symm;
                                 exact h ▸ fun hd => hno12 b hb z hzC2 hd.symm])
  have hT5 : (insert z (insert s1 (A ∪ B)) : Finset V).card = 5 := by
    have hdisj : Disjoint ({z, s1} : Finset V) (A ∪ B) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      rcases hw1 with rfl | rfl <;> [exact hzAB hw2; exact hsAB hw2]
    have hcard_eq : insert z (insert s1 (A ∪ B)) = ({z, s1} : Finset V) ∪ (A ∪ B) := by
      ext w; simp [Finset.mem_union, Finset.mem_insert]
    rw [hcard_eq, Finset.card_union_of_disjoint hdisj, Finset.card_pair hzs,
        Finset.card_union_of_disjoint hAB, Finset.card_singleton, Finset.card_pair hab]
  have hle := htree (insert z (insert s1 (A ∪ B))) (by convert hTtree using 2)
  omega

/-- **Complete 2-Cut 2-Component Structural Dichotomy (Module #267):**
For ANY `2`-cut `{s1, s2}` with `2` disjoint connected closed components `C1, C2`
in a `2`-connected graph `G` with `TreeLe G 4`, **either** `G` has an explicit
Hamiltonian path, **or** one component is a **clique universally adjacent to both
`s1` and `s2`**, while **neither** `s1` nor `s2` dominates the other component. -/
theorem two_cut_two_comps_dichotomy {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {s1 s2 : V} (hs12 : s1 ≠ s2)
    {C1 C2 : Finset V}
    (hC1ne : C1.Nonempty) (hC2ne : C2.Nonempty)
    (hs1C1 : s1 ∉ C1) (hs2C1 : s2 ∉ C1)
    (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (h12 : Disjoint C1 C2)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hclosed2 : ∀ x ∈ C2, ∀ y : V, y ∉ C2 → G.Adj x y → y = s1 ∨ y = s2)
    (hconn1 : (G.induce (C1 : Set V)).Connected)
    (hconn2 : (G.induce (C2 : Set V)).Connected)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ C2) :
    (∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) ∨
    ((∀ x ∈ C1, G.Adj s1 x ∧ G.Adj s2 x) ∧
     (∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → G.Adj a b) ∧
     (∃ x ∈ C2, ¬ G.Adj s1 x) ∧ (∃ x ∈ C2, ¬ G.Adj s2 x)) ∨
    ((∀ x ∈ C2, G.Adj s1 x ∧ G.Adj s2 x) ∧
     (∀ a ∈ C2, ∀ b ∈ C2, a ≠ b → G.Adj a b) ∧
     (∃ x ∈ C1, ¬ G.Adj s1 x) ∧ (∃ x ∈ C1, ¬ G.Adj s2 x)) := by
  classical
  have ho1_ex := hC2ne; obtain ⟨o1, ho1⟩ := ho1_ex
  have ho2_ex := hC1ne; obtain ⟨o2, ho2⟩ := ho2_ex
  obtain ⟨c1, hc1, hs1c1⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12 hC1ne hs1C1 hs2C1 hclosed1
    ⟨o1, Finset.disjoint_left.mp h12.symm ho1, fun h => hs1C2 (h ▸ ho1), fun h => hs2C2 (h ▸ ho1)⟩
  obtain ⟨c2, hc2, hs1c2⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12 hC2ne hs1C2 hs2C2 hclosed2
    ⟨o2, Finset.disjoint_left.mp h12 ho2, fun h => hs1C1 (h ▸ ho2), fun h => hs2C1 (h ▸ ho2)⟩
  obtain ⟨d1, hd1, hs2d1⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12.symm hC1ne hs2C1 hs1C1
    (fun x hx y hy ha => (hclosed1 x hx y hy ha).symm)
    ⟨o1, Finset.disjoint_left.mp h12.symm ho1, fun h => hs2C2 (h ▸ ho1), fun h => hs1C2 (h ▸ ho1)⟩
  obtain ⟨d2, hd2, hs2d2⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12.symm hC2ne hs2C2 hs1C2
    (fun x hx y hy ha => (hclosed2 x hx y hy ha).symm)
    ⟨o2, Finset.disjoint_left.mp h12 ho2, fun h => hs2C1 (h ▸ ho2), fun h => hs1C1 (h ▸ ho2)⟩
  have hdom_s1 := two_cut_two_comps_dominates_one htree hs1C1 hs1C2 hs2C2 h12 hclosed1 hconn1 hconn2
    hc1 hc2 hs1c1 hs1c2
  have hdom_s2 := two_cut_two_comps_dominates_one htree hs2C1 hs2C2 hs1C2 h12
    (fun x hx y hy ha => (hclosed1 x hx y hy ha).symm) hconn1 hconn2 hd1 hd2 hs2d1 hs2d2
  rcases hdom_s1 with h11 | h12_d <;> rcases hdom_s2 with h21 | h22
  · -- Same side `C1`: check if either `s1` or `s2` also dominates `C2` (else `C1` is a clique!).
    by_cases h12' : ∀ x ∈ C2, G.Adj s1 x
    · exact Or.inl (hamPath_of_two_cut_two_comps_opp_dom hG hκ2 htree hs12 hC2ne hC1ne
        hs1C2 hs2C2 hs1C1 hs2C1 h12.symm hclosed2 hclosed1 hconn2 hconn1 h12' h21 (fun x => by
          rcases hcover x with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))]))
    by_cases h22' : ∀ x ∈ C2, G.Adj s2 x
    · exact Or.inl (hamPath_of_two_cut_two_comps_opp_dom hG hκ2 htree hs12 hC1ne hC2ne
        hs1C1 hs2C1 hs1C2 hs2C2 h12 hclosed1 hclosed2 hconn1 hconn2 h11 h22' hcover)
    push Not at h12' h22'
    exact Or.inr (Or.inl ⟨fun x hx => ⟨h11 x hx, h21 x hx⟩,
      fun a ha b hb hab => two_cut_two_comps_clique_of_dom_and_nondom htree hs1C1 hs1C2 hs2C2
        h12 hclosed1 hconn2 h11 hc2 hs1c2 h12' ha hb hab,
      h12', h22'⟩)
  · -- Opposite: `s1` dominates `C1`, `s2` dominates `C2` → Hamiltonian path (#266)!
    exact Or.inl (hamPath_of_two_cut_two_comps_opp_dom hG hκ2 htree hs12 hC1ne hC2ne
      hs1C1 hs2C1 hs1C2 hs2C2 h12 hclosed1 hclosed2 hconn1 hconn2 h11 h22 hcover)
  · -- Opposite: `s2` dominates `C1`, `s1` dominates `C2` → Hamiltonian path (#266)!
    exact Or.inl (hamPath_of_two_cut_two_comps_opp_dom hG hκ2 htree hs12.symm hC1ne hC2ne
      hs2C1 hs1C1 hs2C2 hs1C2 h12
      (fun x hx y hy ha => (hclosed1 x hx y hy ha).symm)
      (fun x hx y hy ha => (hclosed2 x hx y hy ha).symm)
      hconn1 hconn2 h21 h12_d (fun x => by
        rcases hcover x with h | h | h | h <;> [exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]))
  · -- Same side `C2`: check if either `s1` or `s2` also dominates `C1` (else `C2` is a clique!).
    by_cases h11' : ∀ x ∈ C1, G.Adj s1 x
    · exact Or.inl (hamPath_of_two_cut_two_comps_opp_dom hG hκ2 htree hs12 hC1ne hC2ne
        hs1C1 hs2C1 hs1C2 hs2C2 h12 hclosed1 hclosed2 hconn1 hconn2 h11' h22 hcover)
    by_cases h21' : ∀ x ∈ C1, G.Adj s2 x
    · exact Or.inl (hamPath_of_two_cut_two_comps_opp_dom hG hκ2 htree hs12.symm hC1ne hC2ne
        hs2C1 hs1C1 hs2C2 hs1C2 h12
        (fun x hx y hy ha => (hclosed1 x hx y hy ha).symm)
        (fun x hx y hy ha => (hclosed2 x hx y hy ha).symm)
        hconn1 hconn2 h21' h12_d (fun x => by
          rcases hcover x with h | h | h | h <;> [exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]))
    push Not at h11' h21'
    exact Or.inr (Or.inr ⟨fun x hx => ⟨h12_d x hx, h22 x hx⟩,
      fun a ha b hb hab => two_cut_two_comps_clique_of_dom_and_nondom htree hs1C2 hs1C1 hs2C1
        h12.symm hclosed2 hconn1 h12_d hc1 hs1c1 h11' ha hb hab,
      h11', h21'⟩)

end ProofGen.Conjecture199.Kappa2Tree4TwoCompSame
