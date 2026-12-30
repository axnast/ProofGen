import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjFullMaster

/-!
# WOWII Conjecture 199 — A.1: `|C1| = 1, G.Adj s1 s2` Closing `b ~ y0` and `y0 ~ x0` (Module #333)

Extends **Module #332** (`hamPath_of_deg2_adj_master`) with two more explicit
unconditional Hamiltonian path reroutings on `p = pA — a — s1 — b — pM — c — s2 — d — pB`:

1. **`hamPath_of_deg2_adj_reroute_by0`**:
   When **`G.Adj y0 b`**,
     **`pA — a — s1 — v — s2 — d — pB — y0 — b — pM — c`**
   is an explicit unconditional Hamiltonian path of ALL of `G`!
2. **`hamPath_of_deg2_adj_reroute_y0x0`**:
   When **`G.Adj y0 x0`** (i.e., `p` closes to a **Hamiltonian cycle** of `G - {v}`!),
     **`d — pB — y0 — x0 — pA — a — s1 — v — s2 — c — pM.rev — b`**
   is an explicit unconditional Hamiltonian path of ALL of `G`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjRerouteSymm

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Explicit rerouting `pA — a — s1 — v — s2 — d — pB — y0 — b — pM — c` (Module #333).** -/
theorem hamPath_of_deg2_adj_reroute_by0 {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (has1 : G.Adj a s1) (hs2d : G.Adj s2 d) (hy0b : G.Adj y0 b)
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
  let q : G.Walk x0 c :=
    pA.append (Walk.cons has1 (Walk.cons hvs1 (Walk.cons hvs2
      (Walk.cons hs2d (pB.append (Walk.cons hy0b pM))))))
  have hsup : q.support = pA.support ++ [s1, v, s2] ++ pB.support ++ pM.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, v, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2], List.nodup_singleton s2⟩⟩
  have hnd_all : (pA.support ++ [s1, v, s2] ++ pB.support ++ pM.support).Nodup := by
    have h1 := hd_all (fun x hx hM => hdisjMB x hM hx) hndB hndM
    have h2 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hB | hM
      · rcases hx with rfl | rfl | rfl <;>
          [exact hs1_not.2.2 hB; exact hv_not.2.2 hB; exact hs2_not.2.2 hB]
      · rcases hx with rfl | rfl | rfl <;>
          [exact hs1_not.2.1 hM; exact hv_not.2.1 hM; exact hs2_not.2.1 hM]) hnd_mid h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hm | h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs1_not.1 hx; exact hv_not.1 hx; exact hs2_not.1 hx]
      · rcases List.mem_append.mp h' with hB | hM
        · exact hdisjAB x hx hB
        · exact hdisjAM x hx hM) hndA h2
    simpa only [List.append_assoc] using h3
  refine ⟨x0, c, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Hamiltonian-cycle closure `d — pB — y0 — x0 — pA — a — s1 — v — s2 — c — pM.rev — b`
(Module #333):** if `G - {v}` has a Hamiltonian cycle (`G.Adj y0 x0`), `G` is traceable! -/
theorem hamPath_of_deg2_adj_reroute_y0x0 {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (has1 : G.Adj a s1) (hs2c : G.Adj s2 c) (hy0x0 : G.Adj y0 x0)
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
  let q : G.Walk d b :=
    pB.append (Walk.cons hy0x0 (pA.append (Walk.cons has1
      (Walk.cons hvs1 (Walk.cons hvs2 (Walk.cons hs2c pM.reverse))))))
  have hsup : q.support = pB.support ++ pA.support ++ [s1, v, s2] ++ pM.support.reverse := by
    simp only [q, Walk.support_append, Walk.support_cons, Walk.support_reverse,
      List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, v, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2], List.nodup_singleton s2⟩⟩
  have hnd_all : (pB.support ++ pA.support ++ [s1, v, s2] ++ pM.support.reverse).Nodup := by
    have h1 := hd_all (fun x hx hM => by
      have hxM := List.mem_reverse.mp hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        [exact hs1_not.2.1 hxM; exact hv_not.2.1 hxM; exact hs2_not.2.1 hxM])
      hnd_mid (List.nodup_reverse.mpr hndM)
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hm | hM
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact hs1_not.1 hx; exact hv_not.1 hx; exact hs2_not.1 hx]
      · exact hdisjAM x hx (List.mem_reverse.mp hM)) hndA h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hA | h'
      · exact hdisjAB x hA hx
      · rcases List.mem_append.mp h' with hm | hM
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;>
            [exact hs1_not.2.2 hx; exact hv_not.2.2 hx; exact hs2_not.2.2 hx]
        · exact hdisjMB x (List.mem_reverse.mp hM) hx) hndB h2
    simpa only [List.append_assoc] using h3
  refine ⟨d, b, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjRerouteSymm
