import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjAdMaster

/-!
# WOWII Conjecture 199 — A.1: Complete `{x0, y0}–{s1, s2}` Closure Under `G.Adj a b ∧ G.Adj c d` (Module #363)

On `p = pA — a — s1 — b — pM — c — s2 — d — pB` (with `N(v) = {s1, s2}`, `G.Adj s1 s2`),
whenever **`G.Adj a b ∧ G.Adj c d`** holds (one of the 4 exact cases forced by
**#345** `deg2_adj_ds_combined`), `G` decomposes into **two vertex-disjoint
spanning paths**:
- **`P₁ = pA — a — b — pM — c — d — pB`** (endpoints `x0, y0`), and
- **`P₂ = s1 — v — s2`** (endpoints `s1, s2`)!

Consequently, **ANY SINGLE edge** between `{x0, y0}` and `{s1, s2}` **immediately
closes ALL of `G` with an explicit unconditional Hamiltonian path:**
1. `x0 ~ s1`: `s2 — v — s1 — x0 — P₁`
2. `x0 ~ s2`: `s1 — v — s2 — x0 — P₁`
3. `y0 ~ s1`: `P₁ — y0 — s1 — v — s2`
4. `y0 ~ s2`: `P₁ — y0 — s2 — v — s1`

Combined into **`hamPath_deg2_adj_ab_cd_4edge_master`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAbCdClose

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

private lemma ham_of_two_paths {G : SimpleGraph V}
    {p1 p2 q1 q2 : V} (he : G.Adj p2 q1)
    (P1 : G.Walk p1 p2) (P2 : G.Walk q1 q2)
    (hn1 : P1.support.Nodup) (hn2 : P2.support.Nodup)
    (hdisj : ∀ x ∈ P1.support, x ∉ P2.support)
    (hcov : ∀ x : V, x ∈ P1.support ∨ x ∈ P2.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk p1 q2 := P1.append (Walk.cons he P2)
  have hsup : q.support = P1.support ++ P2.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hnd : (P1.support ++ P2.support).Nodup := hd_all hdisj hn1 hn2
  refine ⟨p1, q2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup, List.mem_append]
    exact hcov x
  rw [hfull, Finset.card_univ] at hlen; omega

private lemma build_P1_abcd {G : SimpleGraph V} {x0 y0 a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support) :
    ∃ P1 : G.Walk x0 y0,
      P1.support.Nodup ∧
      (∀ x, x ∈ P1.support ↔ x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) := by
  let P1 : G.Walk x0 y0 := pA.append (Walk.cons hab (pM.append (Walk.cons hcd pB)))
  have hsup : P1.support = pA.support ++ pM.support ++ pB.support := by
    simp only [P1, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
  have hnd : (pA.support ++ pM.support ++ pB.support).Nodup := by
    have h1 := hd_all hdisjMB hndM hndB
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hM | hB
      · exact hdisjAM x hx hM
      · exact hdisjAB x hx hB) hndA h1
    simpa only [List.append_assoc] using h2
  exact ⟨P1, by rw [hsup]; exact hnd, fun x => by
    rw [hsup]; simp only [List.append_assoc, List.mem_append]⟩

/-- **ALL `4` edges `{x0, y0}–{s1, s2}` closed under `G.Adj a b ∧ G.Adj c d` (Module #363)!** -/
theorem hamPath_deg2_adj_ab_cd_4edge_master {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hab : G.Adj a b) (hcd : G.Adj c d)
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
    (∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian) ∨
    (¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2 ∧ ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2) := by
  obtain ⟨P1, hn1, hm1⟩ :=
    build_P1_abcd hab hcd pA pM pB hndA hndM hndB hdisjAM hdisjAB hdisjMB
  let P2a : G.Walk s1 s2 := Walk.cons hvs1 (Walk.cons hvs2.symm Walk.nil)
  have hsup2a : P2a.support = [s1, v, s2] := by simp [P2a]
  have hn2a : P2a.support.Nodup := by
    rw [hsup2a]
    exact List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
      List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs2).symm], List.nodup_singleton s2⟩⟩
  let P2b : G.Walk s2 s1 := Walk.cons hvs2 (Walk.cons hvs1.symm Walk.nil)
  have hsup2b : P2b.support = [s2, v, s1] := by simp [P2b]
  have hn2b : P2b.support.Nodup := by
    rw [hsup2b]
    exact List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
      List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩⟩
  have hdisj_a : ∀ x ∈ P1.support, x ∉ P2a.support := fun x hx1 hx2 => by
    rw [hsup2a] at hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
    rcases (hm1 x).mp hx1 with hA | hM | hB <;> rcases hx2 with rfl | rfl | rfl <;>
      first | exact hs1_not.1 hA | exact hv_not.1 hA | exact hs2_not.1 hA
            | exact hs1_not.2.1 hM | exact hv_not.2.1 hM | exact hs2_not.2.1 hM
            | exact hs1_not.2.2 hB | exact hv_not.2.2 hB | exact hs2_not.2.2 hB
  have hdisj_b : ∀ x ∈ P1.support, x ∉ P2b.support := fun x hx1 hx2 => by
    rw [hsup2b] at hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
    rcases (hm1 x).mp hx1 with hA | hM | hB <;> rcases hx2 with rfl | rfl | rfl <;>
      first | exact hs2_not.1 hA | exact hv_not.1 hA | exact hs1_not.1 hA
            | exact hs2_not.2.1 hM | exact hv_not.2.1 hM | exact hs1_not.2.1 hM
            | exact hs2_not.2.2 hB | exact hv_not.2.2 hB | exact hs1_not.2.2 hB
  by_cases h1 : G.Adj x0 s1
  · exact Or.inl (ham_of_two_paths h1.symm P2b P1 hn2b hn1
      (fun x hx1 hx2 => hdisj_b x hx2 hx1)
      (fun x => by
        rw [hsup2b, hm1]; rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]))
  · by_cases h2 : G.Adj x0 s2
    · exact Or.inl (ham_of_two_paths h2.symm P2a P1 hn2a hn1
        (fun x hx1 hx2 => hdisj_a x hx2 hx1)
        (fun x => by
          rw [hsup2a, hm1]; rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]))
    · by_cases h3 : G.Adj y0 s1
      · exact Or.inl (ham_of_two_paths h3 P1 P2a hn1 hn2a hdisj_a
          (fun x => by
            rw [hsup2a, hm1]; rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]))
      · by_cases h4 : G.Adj y0 s2
        · exact Or.inl (ham_of_two_paths h4 P1 P2b hn1 hn2b hdisj_b
            (fun x => by
              rw [hsup2b, hm1]; rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]))
        · exact Or.inr ⟨h1, h2, h3, h4⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAbCdClose
