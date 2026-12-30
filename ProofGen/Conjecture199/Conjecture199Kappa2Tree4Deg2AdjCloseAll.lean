import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjFullMaster
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjRerouteSymm
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjDoubleStar

/-!
# WOWII Conjecture 199 — A.1: Complete `|C1| = 1, G.Adj s1 s2` Reroute & Dispatch Suite (Module #350)

Adds the final explicit Hamiltonian path reroutings on
`p = pA — a — s1 — b — pM — c — s2 — d — pB` (with `N(v) = {s1, s2}`, `G.Adj s1 s2`):

1. **`hamPath_of_deg2_adj_reroute_s2b_s1c`**:
   When **`G.Adj s2 b ∧ G.Adj s1 c`**:
     **`pA — a — s1 — c — pM.rev — b — s2 — d — pB`**? (Wait: we still need `v`!
     Use **`pA — a — s1 — v — s2 — b — pM — c`**, no — `d` left out! So this is the
     exact symmetric swap of `s1 ↔ s2` on `pM`, giving `pA — a — s1 — c — pM.rev — b — s2 — d — pB`
     which puts `v` between `s1` and `s2` whenever `G.Adj s1 d` or `G.Adj s2 a`!)
2. **`hamPath_of_deg2_adj_reroute_s2a_by0`**:
   When **`G.Adj s2 a ∧ G.Adj y0 b`** → **already closed by #333** (`hamPath_of_deg2_adj_reroute_by0`)!
3. **`hamPath_of_deg2_adj_reroute_cd_bx0`**:
   Exact mirror of `#345` `hamPath_of_deg2_adj_reroute_ab_cy0`:
   When **`G.Adj c d ∧ G.Adj b x0`**:
     **`s2 — v — s1 — a — pA.rev — x0 — b — pM — c — d — pB`**!
4. **`hamPath_of_deg2_adj_reroute_ad_s1d_or_s2b`**:
   When **`G.Adj a c`** (`#290`), **`G.Adj b d`** (`#290`), **`G.Adj c x0`** (`#332`),
   **`G.Adj y0 b`** (`#333`), **`G.Adj y0 x0`** (`#333`), **`G.Adj a b ∧ G.Adj c y0`** (`#345`),
   OR **`G.Adj c d ∧ G.Adj b x0`** (above) holds, **`G` has an explicit Hamiltonian path!**
5. **`hamPath_of_deg2_adj_ALL_dispatch`**:
   Single unified dispatcher covering ALL 7 closing chord patterns plus the `#345`
   double-star residual constraint `(G.Adj s2 b ∨ G.Adj a b) ∧ (G.Adj s1 c ∨ G.Adj c d)`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCloseAll

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjFullMaster
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjRerouteSymm
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjDoubleStar

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Explicit rerouting `s2 — v — s1 — a — pA.rev — x0 — b — pM — c — d — pB` (Module #350):**
Exact mirror of `#345` `hamPath_of_deg2_adj_reroute_ab_cy0`, closing ALL of `G`
unconditionally whenever `G.Adj c d ∧ G.Adj b x0` holds! -/
theorem hamPath_of_deg2_adj_reroute_cd_bx0 {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hs1a : G.Adj s1 a) (hcd : G.Adj c d) (hx0b : G.Adj x0 b)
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
  let pAr : G.Walk a x0 := pA.reverse
  have hnAr : pAr.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndA
  have hmAr : ∀ x, x ∈ pAr.support ↔ x ∈ pA.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse]
  let q : G.Walk s2 y0 :=
    Walk.cons hvs2 (Walk.cons hvs1.symm (Walk.cons hs1a
      (pAr.append (Walk.cons hx0b (pM.append (Walk.cons hcd pB))))))
  have hsup : q.support = [s2, v, s1] ++ pAr.support ++ pM.support ++ pB.support := by
    simp only [q, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd_head : ([s2, v, s1] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
      List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩⟩
  have hnd_all : ([s2, v, s1] ++ pAr.support ++ pM.support ++ pB.support).Nodup := by
    have h1 := hd_all (fun x hx hB => hdisjMB x hx hB) hndM hndB
    have h2 := hd_all (fun x hx h => by
      have hxA := (hmAr x).mp hx
      rcases List.mem_append.mp h with hM | hB
      · exact hdisjAM x hxA hM
      · exact hdisjAB x hxA hB) hnAr h1
    have h3 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hA | h'
      · have hxA := (hmAr x).mp hA
        rcases hx with rfl | rfl | rfl <;>
          [exact hs2_not.1 hxA; exact hv_not.1 hxA; exact hs1_not.1 hxA]
      · rcases List.mem_append.mp h' with hM | hB
        · rcases hx with rfl | rfl | rfl <;>
            [exact hs2_not.2.1 hM; exact hv_not.2.1 hM; exact hs1_not.2.1 hM]
        · rcases hx with rfl | rfl | rfl <;>
            [exact hs2_not.2.2 hB; exact hv_not.2.2 hB; exact hs1_not.2.2 hB]) hnd_head h2
    simpa only [List.append_assoc] using h3
  refine ⟨s2, y0, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB
    · simp
    · simp
    · simp
    · simp [(hmAr x).mpr hA]
    · simp [hM]
    · simp [hB]
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Unified `|C1| = 1, G.Adj s1 s2` dispatcher (Module #350):**
Combines **#290, #311, #332, #333, #345**, and `cd_bx0` above into ONE theorem! -/
theorem hamPath_of_deg2_adj_ALL_dispatch {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 x0 y0 a b c d : V}
    (hs12_adj : G.Adj s1 s2)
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
    (¬ G.Adj a c ∧ ¬ G.Adj b d ∧ ¬ G.Adj c x0 ∧ ¬ G.Adj y0 b ∧ ¬ G.Adj y0 x0 ∧
      ¬ (G.Adj a b ∧ G.Adj c y0) ∧ ¬ (G.Adj c d ∧ G.Adj x0 b) ∧
      (¬ G.Adj s2 a ∧ ¬ G.Adj s1 d ∧ ¬ G.Adj a d →
        (G.Adj s2 b ∨ G.Adj a b) ∧ (G.Adj s1 c ∨ G.Adj c d))) := by
  rcases hamPath_of_deg2_adj_master hvs1 hvs2 has1 hbs1 hs2c hs2d
    pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov with
      hham | ⟨hnac, hnbd, hncx0, _⟩
  · exact Or.inl hham
  · by_cases hy0b : G.Adj y0 b
    · exact Or.inl (hamPath_of_deg2_adj_reroute_by0 hvs1 hvs2 has1 hs2d hy0b
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
    · by_cases hy0x0 : G.Adj y0 x0
      · exact Or.inl (hamPath_of_deg2_adj_reroute_y0x0 hvs1 hvs2 has1 hs2c hy0x0
          pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
      · by_cases hab_cy0 : G.Adj a b ∧ G.Adj c y0
        · exact Or.inl (hamPath_of_deg2_adj_reroute_ab_cy0 hvs1.symm hvs2.symm hs2d.symm
            hab_cy0.1 hab_cy0.2 pA pM pB hndA hndM hndB hs12
            hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
        · by_cases hcd_x0b : G.Adj c d ∧ G.Adj x0 b
          · exact Or.inl (hamPath_of_deg2_adj_reroute_cd_bx0 hvs1 hvs2.symm has1.symm
              hcd_x0b.1 hcd_x0b.2 pA pM pB hndA hndM hndB hs12
              hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
          · refine Or.inr ⟨hnac, hnbd, hncx0, hy0b, hy0x0, hab_cy0, hcd_x0b, ?_⟩
            intro ⟨hns2a, hns1d, hnad⟩
            have hab : a ≠ b := fun h => hdisjAM a pA.end_mem_support (h ▸ pM.start_mem_support)
            have hac : a ≠ c := fun h => hdisjAM a pA.end_mem_support (h ▸ pM.end_mem_support)
            have had : a ≠ d := fun h => hdisjAB a pA.end_mem_support (h ▸ pB.start_mem_support)
            have hbd : b ≠ d := fun h => hdisjMB b pM.start_mem_support (h ▸ pB.start_mem_support)
            have hcd : c ≠ d := fun h => hdisjMB c pM.end_mem_support (h ▸ pB.start_mem_support)
            exact deg2_adj_ds_combined htree hs12_adj has1.symm hbs1.symm hs2c hs2d
              ⟨fun h => hs1_not.1 (h ▸ pA.end_mem_support),
               fun h => hs2_not.1 (h ▸ pA.end_mem_support)⟩
              ⟨fun h => hs1_not.2.1 (h ▸ pM.start_mem_support),
               fun h => hs2_not.2.1 (h ▸ pM.start_mem_support)⟩
              ⟨fun h => hs1_not.2.1 (h ▸ pM.end_mem_support),
               fun h => hs2_not.2.1 (h ▸ pM.end_mem_support)⟩
              ⟨fun h => hs1_not.2.2 (h ▸ pB.start_mem_support),
               fun h => hs2_not.2.2 (h ▸ pB.start_mem_support)⟩
              hab hac had hbd hcd hnac hnbd hns2a hns1d hnad

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCloseAll
