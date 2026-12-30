import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjClose

/-!
# WOWII Conjecture 199 — A.1: Closing `|C1| = 1, G.Adj s1 s2` Rerouting (Module #290)

When `v` is a degree-`2` vertex with `N(v) = {s1, s2}`, `s1 ≠ s2`, `G.Adj s1 s2`,
and `p = pA — a — s1 — b — pM — c — s2 — d — pB` is a Hamiltonian path of
`G - {v}`:

1. **`hamPath_of_deg2_adj_reroute_ac`**:
   If **`G.Adj a c`**, reversing the middle segment **`pM`** produces the explicit
   Hamiltonian path
     **`pA — a — c — pM.rev — b — s1 — v — s2 — d — pB`**
   of ALL of `G`!
2. **`hamPath_of_deg2_adj_reroute_bd`**:
   If **`G.Adj b d`**, reversing the middle segment **`pM`** produces the explicit
   Hamiltonian path
     **`pA — a — s1 — v — s2 — c — pM.rev — b — d — pB`**
   of ALL of `G`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjReroute

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAndU

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Middle-segment reversal rerouting (`a ~ c`, Module #290):**
Given `p = pA — a — s1 — b — pM — c — s2 — d — pB` spanning `G - {v}` with
`G.Adj a c`, produces the explicit Hamiltonian path
**`pA — a — c — pM.rev — b — s1 — v — s2 — d — pB`** of ALL of `G`! -/
theorem hamPath_of_deg2_adj_reroute_ac {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (hbs1 : G.Adj b s1) (hs2d : G.Adj s2 d) (hac : G.Adj a c)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let qL : G.Walk x0 s1 := pA.append (Walk.cons hac (pM.reverse.append (Walk.cons hbs1 Walk.nil)))
  let qR : G.Walk s2 y0 := Walk.cons hs2d pB
  have hsupL : qL.support = pA.support ++ pM.support.reverse ++ [s1] := by
    simp only [qL, Walk.support_append, Walk.support_cons, Walk.support_reverse,
      Walk.support_nil, List.tail_cons, List.append_assoc]
  have hsupR : qR.support = [s2] ++ pB.support := by
    simp only [qR, Walk.support_cons, List.singleton_append]
  have hndL : qL.support.Nodup := by
    rw [hsupL]
    have h1 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp h; subst hs
      exact hs1_not.2.1 (List.mem_reverse.mp hx))
      (List.nodup_reverse.mpr hndM) (List.nodup_singleton s1)
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with h | h
      · exact hdisjAM x hx (List.mem_reverse.mp h)
      · have hs : x = s1 := List.mem_singleton.mp h; subst hs; exact hs1_not.1 hx)
      hndA h1
    simpa only [List.append_assoc] using h2
  have hndR : qR.support.Nodup := by
    rw [hsupR]
    exact List.nodup_cons.mpr ⟨hs2_not.2.2, hndB⟩
  exact hamPath_of_deg2_insert_s1_s2 hvs1 hvs2 qL qR hndL hndR
    (fun x hxL hxR => by
      rw [hsupL] at hxL; rw [hsupR] at hxR
      rcases List.mem_append.mp hxL with h | h
      · rcases List.mem_append.mp h with hA | hM
        · rcases List.mem_cons.mp hxR with rfl | hB
          · exact hs2_not.1 hA
          · exact hdisjAB x hA hB
        · rcases List.mem_cons.mp hxR with rfl | hB
          · exact hs2_not.2.1 (List.mem_reverse.mp hM)
          · exact hdisjMB x (List.mem_reverse.mp hM) hB
      · have hs1x : x = s1 := List.mem_singleton.mp h; subst hs1x
        rcases List.mem_cons.mp hxR with h2 | hB
        · exact hs12 h2
        · exact hs1_not.2.2 hB)
    (fun hvL => by
      rw [hsupL] at hvL
      rcases List.mem_append.mp hvL with h | h
      · rcases List.mem_append.mp h with hA | hM
        · exact hv_not.1 hA
        · exact hv_not.2.1 (List.mem_reverse.mp hM)
      · exact G.ne_of_adj hvs1 (List.mem_singleton.mp h).symm)
    (fun hvR => by
      rw [hsupR] at hvR
      rcases List.mem_cons.mp hvR with h2 | hB
      · exact G.ne_of_adj hvs2 h2
      · exact hv_not.2.2 hB)
    (fun x => by
      rw [hsupL, hsupR]
      rcases hcov x with rfl | rfl | rfl | hA | hM | hB
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (by simp))
      · exact Or.inr (Or.inl (by simp [hA]))
      · exact Or.inr (Or.inl (by simp [hM]))
      · exact Or.inr (Or.inr (by simp [hB])))

/-- **Symmetric middle-segment reversal rerouting (`b ~ d`, Module #290):**
Given `p = pA — a — s1 — b — pM — c — s2 — d — pB` spanning `G - {v}` with
`G.Adj b d`, produces the explicit Hamiltonian path
**`pA — a — s1 — v — s2 — c — pM.rev — b — d — pB`** of ALL of `G`! -/
theorem hamPath_of_deg2_adj_reroute_bd {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (has1 : G.Adj a s1) (hs2c : G.Adj s2 c) (hbd : G.Adj b d)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let qL : G.Walk x0 s1 := pA.append (Walk.cons has1 Walk.nil)
  let qR : G.Walk s2 y0 := Walk.cons hs2c (pM.reverse.append (Walk.cons hbd pB))
  have hsupL : qL.support = pA.support ++ [s1] := by
    simp only [qL, Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons]
  have hsupR : qR.support = [s2] ++ pM.support.reverse ++ pB.support := by
    simp only [qR, Walk.support_cons, Walk.support_append, Walk.support_reverse,
      List.tail_cons, List.append_assoc]
    simp
  have hndL : qL.support.Nodup := by
    rw [hsupL]
    exact hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp h; subst hs; exact hs1_not.1 hx)
      hndA (List.nodup_singleton s1)
  have hndR : qR.support.Nodup := by
    rw [hsupR]
    have h1 := hd_all (fun x hx h => hdisjMB x (List.mem_reverse.mp hx) h)
      (List.nodup_reverse.mpr hndM) hndB
    have h2 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hM | hB
      · exact hs2_not.2.1 (List.mem_reverse.mp hM)
      · exact hs2_not.2.2 hB) (List.nodup_singleton s2) h1
    simpa only [List.append_assoc] using h2
  exact hamPath_of_deg2_insert_s1_s2 hvs1 hvs2 qL qR hndL hndR
    (fun x hxL hxR => by
      rw [hsupL] at hxL; rw [hsupR] at hxR
      rcases List.mem_append.mp hxL with hA | h1
      · rcases List.mem_append.mp hxR with h | hB
        · rcases List.mem_append.mp h with h2 | hM
          · have hs : x = s2 := List.mem_singleton.mp h2; subst hs; exact hs2_not.1 hA
          · exact hdisjAM x hA (List.mem_reverse.mp hM)
        · exact hdisjAB x hA hB
      · have hs1x : x = s1 := List.mem_singleton.mp h1; subst hs1x
        rcases List.mem_append.mp hxR with h | hB
        · rcases List.mem_append.mp h with h2 | hM
          · exact hs12 (List.mem_singleton.mp h2)
          · exact hs1_not.2.1 (List.mem_reverse.mp hM)
        · exact hs1_not.2.2 hB)
    (fun hvL => by
      rw [hsupL] at hvL
      rcases List.mem_append.mp hvL with hA | h1
      · exact hv_not.1 hA
      · exact G.ne_of_adj hvs1 (List.mem_singleton.mp h1).symm)
    (fun hvR => by
      rw [hsupR] at hvR
      rcases List.mem_append.mp hvR with h | hB
      · rcases List.mem_append.mp h with h2 | hM
        · exact G.ne_of_adj hvs2 (List.mem_singleton.mp h2)
        · exact hv_not.2.1 (List.mem_reverse.mp hM)
      · exact hv_not.2.2 hB)
    (fun x => by
      rw [hsupL, hsupR]
      rcases hcov x with rfl | rfl | rfl | hA | hM | hB
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (by simp))
      · exact Or.inr (Or.inl (by simp [hA]))
      · exact Or.inr (Or.inr (by simp [hM]))
      · exact Or.inr (Or.inr (by simp [hB])))

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjReroute
