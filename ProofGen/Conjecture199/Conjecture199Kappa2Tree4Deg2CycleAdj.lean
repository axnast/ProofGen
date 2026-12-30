import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjFull

/-!
# WOWII Conjecture 199 — A.1: `|C1| = 1, G.Adj s1 s2` Cycle-Chord Closure (Module #296)

When `v` is a degree-`2` vertex with `N(v) = {s1, s2}`, `s1 ≠ s2`, and
`G.Adj s1 s2`, and `G - {v}` decomposes into two arcs `p1` (from `a` to `b`)
and `p2` (from `c` to `d`) connecting `s1` and `s2` (`s1 ~ a, d` and `s2 ~ b, c`):

1. **`hamPath_of_deg2_cycle_arc_chord_ac`**:
   If **`G.Adj a c`**, then **`p2.rev — s1 — v — s2 — p1`?**
   Even simpler: **`d — p2.rev — c — a — p1 — b — s2 — v — s1`**!
   Explicit unconditional Hamiltonian path of ALL of `G`!
2. **`hamPath_of_deg2_cycle_arc_chord_bd`**:
   Exact mirror when **`G.Adj b d`**:
   **`a — p1 — b — d — p2.rev — c — s2 — v — s1`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2CycleAdj

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Cycle-arc chord closure (`a ~ c`, Module #296):**
**`d — p2.rev — c — a — p1 — b — s2 — v — s1`** is an explicit Hamiltonian path
of ALL of `G`! -/
theorem hamPath_of_deg2_cycle_arc_chord_ac {G : SimpleGraph V}
    {v s1 s2 a b c d : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hbs2 : G.Adj b s2) (hac : G.Adj c a)
    (p1 : G.Walk a b) (p2 : G.Walk c d)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hdisj : ∀ x ∈ p1.support, x ∉ p2.support)
    (hs1_not : s1 ∉ p1.support ∧ s1 ∉ p2.support)
    (hs2_not : s2 ∉ p1.support ∧ s2 ∉ p2.support)
    (hv_not : v ∉ p1.support ∧ v ∉ p2.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ p1.support ∨ x ∈ p2.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let p : G.Walk d s1 :=
    p2.reverse.append (Walk.cons hac (p1.append (Walk.cons hbs2 (Walk.cons hvs2 (Walk.cons hvs1.symm Walk.nil)))))
  have hsup : p.support = p2.support.reverse ++ p1.support ++ [s2, v, s1] := by
    simp only [p, Walk.support_append, Walk.support_cons, Walk.support_reverse,
      Walk.support_nil, List.tail_cons, List.append_assoc]
  have hnd_tail : ([s2, v, s1] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs2), hs12.symm],
      List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩⟩
  have hnd_all : (p2.support.reverse ++ p1.support ++ [s2, v, s1]).Nodup := by
    have h1 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hs2_not.1 hx
      · exact hv_not.1 hx
      · exact hs1_not.1 hx) hnd1 hnd_tail
    have h2 := hd_all (fun x hx h => by
      have hx2 := List.mem_reverse.mp hx
      rcases List.mem_append.mp h with h1' | ht
      · exact hdisj x h1' hx2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact hs2_not.2 hx2
        · exact hv_not.2 hx2
        · exact hs1_not.2 hx2) (List.nodup_reverse.mpr hnd2) h1
    simpa only [List.append_assoc] using h2
  refine ⟨d, s1, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | h1 | h2 <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Symmetric cycle-arc chord closure (`b ~ d`, Module #296):**
**`a — p1 — b — d — p2.rev — c — s2 — v — s1`** is an explicit Hamiltonian path
of ALL of `G`! -/
theorem hamPath_of_deg2_cycle_arc_chord_bd {G : SimpleGraph V}
    {v s1 s2 a b c d : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hcs2 : G.Adj c s2) (hbd : G.Adj b d)
    (p1 : G.Walk a b) (p2 : G.Walk c d)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hdisj : ∀ x ∈ p1.support, x ∉ p2.support)
    (hs1_not : s1 ∉ p1.support ∧ s1 ∉ p2.support)
    (hs2_not : s2 ∉ p1.support ∧ s2 ∉ p2.support)
    (hv_not : v ∉ p1.support ∧ v ∉ p2.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x ∈ p1.support ∨ x ∈ p2.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let p : G.Walk a s1 :=
    p1.append (Walk.cons hbd (p2.reverse.append (Walk.cons hcs2 (Walk.cons hvs2 (Walk.cons hvs1.symm Walk.nil)))))
  have hsup : p.support = p1.support ++ p2.support.reverse ++ [s2, v, s1] := by
    simp only [p, Walk.support_append, Walk.support_cons, Walk.support_reverse,
      Walk.support_nil, List.tail_cons, List.append_assoc]
  have hnd_tail : ([s2, v, s1] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs2), hs12.symm],
      List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩⟩
  have hnd_all : (p1.support ++ p2.support.reverse ++ [s2, v, s1]).Nodup := by
    have h1 := hd_all (fun x hx h => by
      have hx2 := List.mem_reverse.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hs2_not.2 hx2
      · exact hv_not.2 hx2
      · exact hs1_not.2 hx2) (List.nodup_reverse.mpr hnd2) hnd_tail
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with h2' | ht
      · exact hdisj x hx (List.mem_reverse.mp h2')
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact hs2_not.1 hx
        · exact hv_not.1 hx
        · exact hs1_not.1 hx) hnd1 h1
    simpa only [List.append_assoc] using h2
  refine ⟨a, s1, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | h1 | h2 <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2CycleAdj
