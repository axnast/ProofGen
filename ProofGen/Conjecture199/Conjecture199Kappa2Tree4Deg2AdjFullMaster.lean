import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjClose
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjNoChord
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2CycleAdj

/-!
# WOWII Conjecture 199 — A.1: Master Closure of `|C1| = 1, G.Adj s1 s2` (Module #332)

Unifies **#275, #285, #290, #293, #296, #311** and adds a new explicit
rerouting path:

1. **`hamPath_of_deg2_adj_reroute_x0c_bd`**:
   On `pA — a — s1 — b — pM — c — s2 — d — pB`, when **`G.Adj x0 c`** (and
   `G.Adj a s1, G.Adj s1 v, G.Adj v s2, G.Adj s2 d`):
     **`b — pM — c — x0 — pA — a — s1 — v — s2 — d — pB`**
   is an **explicit unconditional Hamiltonian path of ALL of `G`!**
2. **`hamPath_of_deg2_adj_master`**:
   Dispatches `p = pA — a — s1 — b — pM — c — s2 — d — pB` across ALL verified
   closing chords:
   - `G.Adj a c` (**#290**),
   - `G.Adj b d` (**#290**),
   - `G.Adj x0 c` (new above!),
   - `G.Adj a d ∧ G.Adj y0 b` (**#311**),
   or returns the exact residual **`¬ G.Adj a c ∧ ¬ G.Adj b d ∧ ¬ G.Adj x0 c`**!
3. Re-exports **`a1_adj_delete_kappa2`**, **`a1_adj_delete_tree4`**,
   **`a1_adj_end_s1_or_s2`** (**#285**), and **`a1_adj_insert_s1_s2`** (**#275**).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjFullMaster

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAndU
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjReroute
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjNoChord

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev a1_adj_delete_kappa2 := @kappa_ge_two_delete_deg2_of_adj
abbrev a1_adj_delete_tree4 := @tree_le_delete_deg2
abbrev a1_adj_end_s1_or_s2 := @hamPath_of_deg2_adj_end_s1_or_s2
abbrev a1_adj_insert_s1_s2 := @hamPath_of_deg2_insert_s1_s2

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Explicit rerouting `b — pM — c — x0 — pA — a — s1 — v — s2 — d — pB` (Module #332):**
Closes ALL of `G` unconditionally whenever `G.Adj c x0` holds! -/
theorem hamPath_of_deg2_adj_reroute_cx0 {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (has1 : G.Adj a s1) (hs2d : G.Adj s2 d) (hcx0 : G.Adj c x0)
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
  let q : G.Walk b y0 :=
    pM.append (Walk.cons hcx0 (pA.append (Walk.cons has1
      (Walk.cons hvs1 (Walk.cons hvs2 (Walk.cons hs2d pB))))))
  have hsup : q.support = pM.support ++ pA.support ++ [s1, v, s2] ++ pB.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, v, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2], List.nodup_singleton s2⟩⟩
  have hnd_all : (pM.support ++ pA.support ++ [s1, v, s2] ++ pB.support).Nodup := by
    have h1 := hd_all (fun x hx hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hs1_not.2.2 hB
      · exact hv_not.2.2 hB
      · exact hs2_not.2.2 hB) hnd_mid hndB
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hm | hB
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact hs1_not.1 hx
        · exact hv_not.1 hx
        · exact hs2_not.1 hx
      · exact hdisjAB x hx hB) hndA h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hA | h'
      · exact hdisjAM x hA hx
      · rcases List.mem_append.mp h' with hm | hB
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact hs1_not.2.1 hx
          · exact hv_not.2.1 hx
          · exact hs2_not.2.1 hx
        · exact hdisjMB x hx hB) hndM h2
    simpa only [List.append_assoc] using h3
  refine ⟨b, y0, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB <;> simp [*]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Unified `|C1| = 1, G.Adj s1 s2` chord master (Module #332):**
Dispatches `a ~ c`, `b ~ d`, `c ~ x0`, and `a ~ d ∧ y0 ~ b` in one theorem! -/
theorem hamPath_of_deg2_adj_master {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (has1 : G.Adj a s1) (hbs1 : G.Adj b s1)
    (hs2c : G.Adj s2 c) (hs2d : G.Adj s2 d)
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
    (¬ G.Adj a c ∧ ¬ G.Adj b d ∧ ¬ G.Adj c x0 ∧ ¬ (G.Adj a d ∧ G.Adj y0 b)) := by
  by_cases hac : G.Adj a c
  · exact Or.inl (hamPath_of_deg2_adj_reroute_ac hvs1 hvs2 hbs1 hs2d hac
      pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
  · by_cases hbd : G.Adj b d
    · exact Or.inl (hamPath_of_deg2_adj_reroute_bd hvs1 hvs2 has1 hs2c hbd
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
    · by_cases hcx0 : G.Adj c x0
      · exact Or.inl (hamPath_of_deg2_adj_reroute_cx0 hvs1 hvs2 has1 hs2d hcx0
          pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
      · by_cases had_y0b : G.Adj a d ∧ G.Adj y0 b
        · exact Or.inl (hamPath_of_deg2_adj_reroute_ad_y0b hvs1.symm hvs2.symm hs2c.symm
            had_y0b.1 had_y0b.2 pA pM pB hndA hndM hndB hs12
            hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
        · exact Or.inr ⟨hac, hbd, hcx0, had_y0b⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjFullMaster
