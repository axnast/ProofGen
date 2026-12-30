import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjCase3PM

/-!
# WOWII Conjecture 199 — A.1: Universal Radius-3 Law Around `v` for `|C1| = 1` (Module #378)

For **ANY** connected `TreeLe G 4` graph containing a degree-2 vertex `v` with `N(v) = {s1, s2}`
(whether `G.Adj s1 s2` or not!):

1. **`tree4_no_induced_ge4_shortest_walk`**:
   No shortest (minimum-length) walk in a `TreeLe G 4` graph can have length **`≥ 4`**
   (the first 5 vertices form an induced `P₅`!).
   Hence **`∀ x y : V, ∃ p : G.Walk x y, p.length ≤ 3`** (every connected `TreeLe G 4`
   graph has **diameter ≤ 3**)!
2. **`deg2_radius2_from_cut`**:
   For ANY `w : V` in a connected `TreeLe G 4` graph with `N(v) = {s1, s2}`:
   `w = v ∨ w = s1 ∨ w = s2 ∨ G.Adj w s1 ∨ G.Adj w s2 ∨ (∃ u, G.Adj w u ∧ (G.Adj u s1 ∨ G.Adj u s2))`.
   (In particular, every vertex `w` outside `{v, s1, s2} ∪ N(s1) ∪ N(s2)` has a neighbor in `N(s1) ∪ N(s2)`!)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2Radius3

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. Every connected `TreeLe G 4` graph has diameter `≤ 3` (Module #378)!** -/
theorem tree4_diam_le_three {G : SimpleGraph V}
    (hG : G.Connected) (htree : TreeLe G 4) (x y : V) :
    ∃ p : G.Walk x y, p.length ≤ 3 := by
  classical
  have hne : {n : ℕ | ∃ p : G.Walk x y, p.length = n}.Nonempty := by
    obtain ⟨p⟩ := hG.preconnected x y
    exact ⟨p.length, p, rfl⟩
  let d := sInf {n : ℕ | ∃ p : G.Walk x y, p.length = n}
  obtain ⟨p, hp⟩ := Nat.sInf_mem hne
  have hmin : ∀ {u w : V} (q : G.Walk u w), G.dist u w ≤ q.length := fun q =>
    SimpleGraph.dist_le q
  refine ⟨p, ?_⟩
  by_contra hgt
  push Not at hgt
  have hdist_eq : ∀ {a b : V} (r1 : G.Walk x a) (r2 : G.Walk a b) (r3 : G.Walk b y),
      p = r1.append (r2.append r3) →
      ∀ q : G.Walk a b, r2.length ≤ q.length := by
    intro a b r1 r2 r3 heq q
    have hfull : (r1.append (q.append r3)).length = r1.length + q.length + r3.length := by
      simp [Walk.length_append, Nat.add_assoc]
    have horig : p.length = r1.length + r2.length + r3.length := by
      rw [heq]; simp [Walk.length_append, Nat.add_assoc]
    have hle : d ≤ (r1.append (q.append r3)).length :=
      Nat.sInf_le ⟨r1.append (q.append r3), rfl⟩
    omega
  -- Extract the first 5 vertices of `p`: x — v1 — v2 — v3 — v4 — rest
  cases hp_eq : p with
  | nil => rw [hp_eq] at hgt; simp at hgt
  | @cons _ v1 _ h01 p1 =>
    cases p1 with
    | nil => rw [hp_eq] at hgt; simp at hgt
    | @cons _ v2 _ h12 p2 =>
      cases p2 with
      | nil => rw [hp_eq] at hgt; simp at hgt
      | @cons _ v3 _ h23 p3 =>
        cases p3 with
        | nil => rw [hp_eq] at hgt; simp at hgt
        | @cons _ v4 _ h34 p4 =>
          have hno : ∀ {a b : V} (r1 : G.Walk x a) (r2 : G.Walk a b) (r3 : G.Walk b y),
              Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 p4))) =
                r1.append (r2.append r3) →
              2 ≤ r2.length → ¬ G.Adj a b := by
            intro a b r1 r2 r3 heq h2 hab
            have := hdist_eq r1 r2 r3 (hp_eq.trans heq) (Walk.cons hab Walk.nil)
            simp at this; omega
          have h02 : ¬ G.Adj x v2 :=
            hno Walk.nil (Walk.cons h01 (Walk.cons h12 Walk.nil))
              (Walk.cons h23 (Walk.cons h34 p4)) rfl (by simp)
          have h03 : ¬ G.Adj x v3 :=
            hno Walk.nil (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil)))
              (Walk.cons h34 p4) rfl (by simp)
          have h04 : ¬ G.Adj x v4 :=
            hno Walk.nil (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 Walk.nil))))
              p4 rfl (by simp)
          have h13 : ¬ G.Adj v1 v3 :=
            hno (Walk.cons h01 Walk.nil) (Walk.cons h12 (Walk.cons h23 Walk.nil))
              (Walk.cons h34 p4) rfl (by simp)
          have h14 : ¬ G.Adj v1 v4 :=
            hno (Walk.cons h01 Walk.nil) (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 Walk.nil)))
              p4 rfl (by simp)
          have h24 : ¬ G.Adj v2 v4 :=
            hno (Walk.cons h01 (Walk.cons h12 Walk.nil)) (Walk.cons h23 (Walk.cons h34 Walk.nil))
              p4 rfl (by simp)
          have hne_pair : ∀ {a b : V} (r1 : G.Walk x a) (r2 : G.Walk a b) (r3 : G.Walk b y),
              Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 p4))) =
                r1.append (r2.append r3) →
              1 ≤ r2.length → a ≠ b := by
            intro a b r1 r2 r3 heq h1 hab
            subst hab
            have := hdist_eq r1 r2 r3 (hp_eq.trans heq) Walk.nil
            have h0 : (Walk.nil : G.Walk a a).length = 0 := rfl
            omega
          have hn01 : x ≠ v1 := G.ne_of_adj h01
          have hn12 : v1 ≠ v2 := G.ne_of_adj h12
          have hn23 : v2 ≠ v3 := G.ne_of_adj h23
          have hn34 : v3 ≠ v4 := G.ne_of_adj h34
          have hn02 : x ≠ v2 :=
            hne_pair Walk.nil (Walk.cons h01 (Walk.cons h12 Walk.nil))
              (Walk.cons h23 (Walk.cons h34 p4)) rfl (by simp)
          have hn03 : x ≠ v3 :=
            hne_pair Walk.nil (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil)))
              (Walk.cons h34 p4) rfl (by simp)
          have hn04 : x ≠ v4 :=
            hne_pair Walk.nil (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 Walk.nil))))
              p4 rfl (by simp)
          have hn13 : v1 ≠ v3 :=
            hne_pair (Walk.cons h01 Walk.nil) (Walk.cons h12 (Walk.cons h23 Walk.nil))
              (Walk.cons h34 p4) rfl (by simp)
          have hn14 : v1 ≠ v4 :=
            hne_pair (Walk.cons h01 Walk.nil) (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 Walk.nil)))
              p4 rfl (by simp)
          have hn24 : v2 ≠ v4 :=
            hne_pair (Walk.cons h01 (Walk.cons h12 Walk.nil)) (Walk.cons h23 (Walk.cons h34 Walk.nil))
              p4 rfl (by simp)
          exact no_induced_p5_of_tree_le_4 htree h01 h12 h23 h34
            h02 h03 h04 h13 h14 h24
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, and_true]
              exact ⟨⟨hn01, hn02, hn03, hn04⟩, ⟨hn12, hn13, hn14⟩,
                     ⟨hn23, hn24⟩, ⟨hn34, not_false⟩⟩)

/-- **2. Every vertex `w` in a connected `TreeLe G 4` graph with `N(v) = {s1, s2}`
is at distance `≤ 2` from `{s1, s2}` (Module #378)!** -/
theorem deg2_radius2_from_cut {G : SimpleGraph V}
    (hG : G.Connected) (htree : TreeLe G 4)
    {v s1 s2 : V} (hv_nbr : ∀ x : V, G.Adj v x → x = s1 ∨ x = s2)
    (w : V) :
    w = v ∨ w = s1 ∨ w = s2 ∨ G.Adj w s1 ∨ G.Adj w s2 ∨
      ∃ u : V, G.Adj w u ∧ (G.Adj u s1 ∨ G.Adj u s2) := by
  obtain ⟨p, hp⟩ := tree4_diam_le_three hG htree v w
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ x _ hvx p1 =>
    have hxs : x = s1 ∨ x = s2 := hv_nbr x hvx
    cases p1 with
    | nil => rcases hxs with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))]
    | @cons _ y _ hxy p2 =>
      cases p2 with
      | nil =>
        rcases hxs with rfl | rfl <;>
          [exact Or.inr (Or.inr (Or.inr (Or.inl hxy.symm)));
           exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hxy.symm))))]
      | @cons _ z _ hyz p3 =>
        cases p3 with
        | nil =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨y, hyz.symm, by
            rcases hxs with rfl | rfl <;> [exact Or.inl hxy.symm; exact Or.inr hxy.symm]⟩))))
        | cons _ _ => simp at hp; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2Radius3
