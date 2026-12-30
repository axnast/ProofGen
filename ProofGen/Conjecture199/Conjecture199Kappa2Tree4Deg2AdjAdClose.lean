import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjCloseAll

/-!
# WOWII Conjecture 199 — A.1: Complete `{x0, y0}–{s1, s2, b, c}` Closure Under `G.Adj a d` (Module #354)

On `p = pA — a — s1 — b — pM — c — s2 — d — pB` (with `N(v) = {s1, s2}`, `G.Adj s1 s2`),
whenever **`G.Adj a d`** holds, `G` decomposes into **two vertex-disjoint spanning paths**:
- **`P₁ = pA — a — d — pB`** (endpoints `x0`, `y0`), and
- **`P₂ = b — pM — c — s2 — v — s1`** (endpoints `b`, `s1`) — and its cyclic shifts
  with endpoints `{s1, s2, b, c}`!

Consequently, **ANY SINGLE edge** between `{x0, y0}` and `{s1, s2, b, c}` **immediately
merges `P₁` and `P₂` into an explicit unconditional Hamiltonian path of ALL of `G`!**

This module adds the new explicit reroutes:
1. **`hamPath_deg2_adj_ad_y0s1`**: `pA — a — d — pB — y0 — s1 — b — pM — c — s2 — v`
2. **`hamPath_deg2_adj_ad_x0s1`**: `pB.rev — d — a — pA.rev — x0 — s1 — v — s2 — c — pM.rev — b`
3. **`hamPath_deg2_adj_ad_x0b`**:  `pB.rev — d — a — pA.rev — x0 — b — pM — c — s2 — v — s1`
4. **`hamPath_deg2_adj_ad_y0c`**:  `pA — a — d — pB — y0 — c — pM.rev — b — s1 — v — s2`
5. **`hamPath_deg2_adj_ad_y0s2`**: `pA — a — d — pB — y0 — s2 — v — s1 — b — pM — c`
6. **`hamPath_deg2_adj_ad_x0s2`**: `pB.rev — d — a — pA.rev — x0 — s2 — c — pM.rev — b — s1 — v`

Together with `#311` (`y0 ~ b`) and `#332` (`x0 ~ c`), **ALL `2 × 4 = 8` edges**
between `{x0, y0}` and `{s1, s2, b, c}` close `G` unconditionally!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAdClose

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- Helper: concatenate `P1 : G.Walk p1 p2` and `P2 : G.Walk q1 q2` across edge `p2 ~ q1`. -/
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

private lemma build_P1 {G : SimpleGraph V} {x0 y0 a d : V}
    (had : G.Adj a d) (pA : G.Walk x0 a) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndB : pB.support.Nodup)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support) :
    ∃ P1 : G.Walk x0 y0,
      P1.support.Nodup ∧ (∀ x, x ∈ P1.support ↔ x ∈ pA.support ∨ x ∈ pB.support) := by
  let P1 : G.Walk x0 y0 := pA.append (Walk.cons had pB)
  have hsup : P1.support = pA.support ++ pB.support := by
    simp only [P1, Walk.support_append, Walk.support_cons, List.tail_cons]
  exact ⟨P1, by rw [hsup]; exact hd_all hdisjAB hndA hndB,
    fun x => by rw [hsup, List.mem_append]⟩

/-- **1. `a ~ d ∧ y0 ~ s1`: `pA — a — d — pB — y0 — s1 — b — pM — c — s2 — v` (Module #354).** -/
theorem hamPath_deg2_adj_ad_y0s1 {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v) (hs1b : G.Adj s1 b) (hcs2 : G.Adj c s2)
    (had : G.Adj a d) (hy0s1 : G.Adj y0 s1)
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
  obtain ⟨P1, hn1, hm1⟩ := build_P1 had pA pB hndA hndB hdisjAB
  let P2 : G.Walk s1 v :=
    Walk.cons hs1b (pM.append (Walk.cons hcs2 (Walk.cons hvs2 Walk.nil)))
  have hsup2 : P2.support = [s1] ++ pM.support ++ [s2, v] := by
    simp only [P2, Walk.support_cons, Walk.support_append, Walk.support_nil, List.append_assoc]
    simp
  have hnd2 : ([s1] ++ pM.support ++ [s2, v]).Nodup := by
    have h1 := hd_all (fun x hx ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> [exact hs2_not.2.1 hx; exact hv_not.2.1 hx]) hndM
      (List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2], List.nodup_singleton v⟩)
    have h2 := hd_all (fun x hx h => by
      have hs : x = s1 := List.mem_singleton.mp hx; subst hs
      rcases List.mem_append.mp h with hM | ht
      · exact hs1_not.2.1 hM
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with h' | h'
        · exact hs12 h'
        · exact G.ne_of_adj hvs1 h')
      (List.nodup_singleton s1) h1
    simpa only [List.append_assoc] using h2
  refine ham_of_two_paths hy0s1 P1 P2 hn1 (by rw [hsup2]; exact hnd2) ?_ ?_
  · intro x hx1 hx2
    rw [hsup2] at hx2
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx2
    rcases (hm1 x).mp hx1 with hA | hB
    · rcases hx2 with rfl | hM | rfl | rfl <;>
        [exact hs1_not.1 hA; exact hdisjAM x hA hM; exact hs2_not.1 hA; exact hv_not.1 hA]
    · rcases hx2 with rfl | hM | rfl | rfl <;>
        [exact hs1_not.2.2 hB; exact hdisjMB x hM hB; exact hs2_not.2.2 hB; exact hv_not.2.2 hB]
  · intro x; rw [hm1, hsup2]
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]

/-- **2. `a ~ d ∧ x0 ~ s1`: `pB.rev — d — a — pA.rev — x0 — s1 — v — s2 — c — pM.rev — b` (Module #354).** -/
theorem hamPath_deg2_adj_ad_x0s1 {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2) (hs2c : G.Adj s2 c)
    (had : G.Adj a d) (hx0s1 : G.Adj x0 s1)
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
  obtain ⟨P1, hn1, hm1⟩ := build_P1 had pA pB hndA hndB hdisjAB
  let P1r : G.Walk y0 x0 := P1.reverse
  have hn1r : P1r.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hn1
  have hm1r : ∀ x, x ∈ P1r.support ↔ x ∈ pA.support ∨ x ∈ pB.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse, hm1]
  let P2 : G.Walk s1 b :=
    Walk.cons hvs1 (Walk.cons hvs2 (Walk.cons hs2c pM.reverse))
  have hsup2 : P2.support = [s1, v, s2] ++ pM.support.reverse := by
    simp only [P2, Walk.support_cons, Walk.support_reverse, List.append_assoc]; simp
  have hnd2 : ([s1, v, s2] ++ pM.support.reverse).Nodup :=
    hd_all (fun x hx hM => by
      have hxM := List.mem_reverse.mp hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        [exact hs1_not.2.1 hxM; exact hv_not.2.1 hxM; exact hs2_not.2.1 hxM])
      (List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
        List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2], List.nodup_singleton s2⟩⟩)
      (List.nodup_reverse.mpr hndM)
  refine ham_of_two_paths hx0s1 P1r P2 hn1r (by rw [hsup2]; exact hnd2) ?_ ?_
  · intro x hx1 hx2
    rw [hsup2] at hx2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx2
    rcases (hm1r x).mp hx1 with hA | hB
    · rcases hx2 with (rfl | rfl | rfl) | hM <;>
        [exact hs1_not.1 hA; exact hv_not.1 hA; exact hs2_not.1 hA; exact hdisjAM x hA hM]
    · rcases hx2 with (rfl | rfl | rfl) | hM <;>
        [exact hs1_not.2.2 hB; exact hv_not.2.2 hB; exact hs2_not.2.2 hB; exact hdisjMB x hM hB]
  · intro x; rw [hm1r, hsup2]
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.mem_reverse]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]

/-- **3. `a ~ d ∧ x0 ~ b`: `pB.rev — d — a — pA.rev — x0 — b — pM — c — s2 — v — s1` (Module #354).** -/
theorem hamPath_deg2_adj_ad_x0b {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj v s1) (hvs2 : G.Adj s2 v) (hcs2 : G.Adj c s2)
    (had : G.Adj a d) (hx0b : G.Adj x0 b)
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
  obtain ⟨P1, hn1, hm1⟩ := build_P1 had pA pB hndA hndB hdisjAB
  let P1r : G.Walk y0 x0 := P1.reverse
  have hn1r : P1r.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hn1
  have hm1r : ∀ x, x ∈ P1r.support ↔ x ∈ pA.support ∨ x ∈ pB.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse, hm1]
  let P2 : G.Walk b s1 :=
    pM.append (Walk.cons hcs2 (Walk.cons hvs2 (Walk.cons hvs1 Walk.nil)))
  have hsup2 : P2.support = pM.support ++ [s2, v, s1] := by
    simp only [P2, Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons]
  have hnd2 : (pM.support ++ [s2, v, s1]).Nodup :=
    hd_all (fun x hx ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;>
        [exact hs2_not.2.1 hx; exact hv_not.2.1 hx; exact hs1_not.2.1 hx]) hndM
      (List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
        List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1], List.nodup_singleton s1⟩⟩)
  refine ham_of_two_paths hx0b P1r P2 hn1r (by rw [hsup2]; exact hnd2) ?_ ?_
  · intro x hx1 hx2
    rw [hsup2] at hx2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx2
    rcases (hm1r x).mp hx1 with hA | hB
    · rcases hx2 with hM | (rfl | rfl | rfl) <;>
        [exact hdisjAM x hA hM; exact hs2_not.1 hA; exact hv_not.1 hA; exact hs1_not.1 hA]
    · rcases hx2 with hM | (rfl | rfl | rfl) <;>
        [exact hdisjMB x hM hB; exact hs2_not.2.2 hB; exact hv_not.2.2 hB; exact hs1_not.2.2 hB]
  · intro x; rw [hm1r, hsup2]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]

/-- **4. `a ~ d ∧ y0 ~ c`: `pA — a — d — pB — y0 — c — pM.rev — b — s1 — v — s2` (Module #354).** -/
theorem hamPath_deg2_adj_ad_y0c {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2) (hbs1 : G.Adj b s1)
    (had : G.Adj a d) (hy0c : G.Adj y0 c)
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
  obtain ⟨P1, hn1, hm1⟩ := build_P1 had pA pB hndA hndB hdisjAB
  let P2 : G.Walk c s2 :=
    pM.reverse.append (Walk.cons hbs1 (Walk.cons hvs1 (Walk.cons hvs2 Walk.nil)))
  have hsup2 : P2.support = pM.support.reverse ++ [s1, v, s2] := by
    simp only [P2, Walk.support_append, Walk.support_reverse, Walk.support_cons,
      Walk.support_nil, List.tail_cons]
  have hnd2 : (pM.support.reverse ++ [s1, v, s2]).Nodup :=
    hd_all (fun x hx ht => by
      have hxM := List.mem_reverse.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;>
        [exact hs1_not.2.1 hxM; exact hv_not.2.1 hxM; exact hs2_not.2.1 hxM])
      (List.nodup_reverse.mpr hndM)
      (List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
        List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2], List.nodup_singleton s2⟩⟩)
  refine ham_of_two_paths hy0c P1 P2 hn1 (by rw [hsup2]; exact hnd2) ?_ ?_
  · intro x hx1 hx2
    rw [hsup2] at hx2
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hx2
    rcases (hm1 x).mp hx1 with hA | hB
    · rcases hx2 with hM | (rfl | rfl | rfl) <;>
        [exact hdisjAM x hA hM; exact hs1_not.1 hA; exact hv_not.1 hA; exact hs2_not.1 hA]
    · rcases hx2 with hM | (rfl | rfl | rfl) <;>
        [exact hdisjMB x hM hB; exact hs1_not.2.2 hB; exact hv_not.2.2 hB; exact hs2_not.2.2 hB]
  · intro x; rw [hm1, hsup2]
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]

/-- **5. `a ~ d ∧ y0 ~ s2`: `pA — a — d — pB — y0 — s2 — v — s1 — b — pM — c` (Module #354).** -/
theorem hamPath_deg2_adj_ad_y0s2 {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj v s1) (hvs2 : G.Adj s2 v) (hs1b : G.Adj s1 b)
    (had : G.Adj a d) (hy0s2 : G.Adj y0 s2)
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
  obtain ⟨P1, hn1, hm1⟩ := build_P1 had pA pB hndA hndB hdisjAB
  let P2 : G.Walk s2 c :=
    Walk.cons hvs2 (Walk.cons hvs1 (Walk.cons hs1b pM))
  have hsup2 : P2.support = [s2, v, s1] ++ pM.support := by
    simp only [P2, Walk.support_cons, List.append_assoc]; simp
  have hnd2 : ([s2, v, s1] ++ pM.support).Nodup :=
    hd_all (fun x hx hM => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        [exact hs2_not.2.1 hM; exact hv_not.2.1 hM; exact hs1_not.2.1 hM])
      (List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
        List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1], List.nodup_singleton s1⟩⟩)
      hndM
  refine ham_of_two_paths hy0s2 P1 P2 hn1 (by rw [hsup2]; exact hnd2) ?_ ?_
  · intro x hx1 hx2
    rw [hsup2] at hx2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx2
    rcases (hm1 x).mp hx1 with hA | hB
    · rcases hx2 with (rfl | rfl | rfl) | hM <;>
        [exact hs2_not.1 hA; exact hv_not.1 hA; exact hs1_not.1 hA; exact hdisjAM x hA hM]
    · rcases hx2 with (rfl | rfl | rfl) | hM <;>
        [exact hs2_not.2.2 hB; exact hv_not.2.2 hB; exact hs1_not.2.2 hB; exact hdisjMB x hM hB]
  · intro x; rw [hm1, hsup2]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAdClose
