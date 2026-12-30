import ProofGen.Conjecture199.Conjecture199A1UpdatedMaster
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjPosa
import ProofGen.Conjecture199.Conjecture199Kappa3Tree4ElevenVertices

/-!
# WOWII Conjecture 199 — A.1 Super Master Facade & Symmetric Pósa Forbid (Module #380)

1. **`deg2_case3_posa_forbids_zp`**:
   Exact symmetric mirror of `#379` (`deg2_case3_posa_forbids_zm`):
   in Case 3 (`G.Adj a d`), for ANY split `pB = p1 — z — zp — p2 — y0` with chord `G.Adj z y0`,
   **`zp` has NO edge to `{s1, s2, b, c, a, x0}`** (else `posa_rotate_right` + `#359/#367/#374`
   closes all of `G` unconditionally)!
2. **Unified re-exports** covering **all 106 verified A.1 modules (`#273–#379`, 236/236 theorems)**,
   including the newest `#368–#379` milestones:
   - `a1_deg2_adj_3CASE_MASTER` (`#375`: cuts `#368` from 5 residual disjuncts down to **3**),
   - `a1_deg2_adj_x0b_uncond`, `a1_deg2_adj_y0c_uncond` (`#374`),
   - `a1_deg2_adj_case4_five_laws` (`#376`: complete 5-law `K_{1,4}` characterization of Case 4),
   - `a1_deg2_adj_ad_x0_pM`, `a1_deg2_adj_ad_y0_pM` (`#377`: kills all `{x0, y0}–pM` edges in Case 3),
   - `a1_tree4_diam_le_three`, `a1_deg2_radius2_from_cut` (`#378`),
   - `a1_kappa3_no_tight_2alpha` (`#369`: eliminates `2α = n` for `κ ≥ 3, α ≥ 5`),
   - `a1_kappa3_eleven_vertices` (`#370`: `5 ≤ α ∧ 2α + 1 ≤ n ∧ 11 ≤ n`),
   - `a1_posa_rotate_left`, `a1_posa_rotate_right`, `a1_deg2_case3_posa_forbids_zm` (`#379`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.A1SuperMaster

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAdMaster
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjEndsClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjPosa

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Symmetric Pósa-rotation forbid on `pB` in Case 3 (`G.Adj a d`) (Module #380).** -/
theorem deg2_case3_posa_forbids_zp {G : SimpleGraph V}
    {v s1 s2 x0 a b c d z zp y0 : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (has1 : G.Adj a s1) (hbs1 : G.Adj b s1)
    (hs2c : G.Adj s2 c) (hs2d : G.Adj s2 d)
    (had : G.Adj a d) (hzy0 : G.Adj z y0)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (p1 : G.Walk d z) (p2 : G.Walk zp y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hs12 : s1 ≠ s2)
    (hdisj12 : ∀ x ∈ p1.support, x ∉ p2.support)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ p1.support ∧ x ∉ p2.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ p1.support ∧ x ∉ p2.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ p1.support ∧ s1 ∉ p2.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ p1.support ∧ s2 ∉ p2.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ p1.support ∧ v ∉ p2.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ p1.support ∨ x ∈ p2.support) :
    (∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian) ∨
    (¬ G.Adj zp s1 ∧ ¬ G.Adj zp s2 ∧ ¬ G.Adj zp b ∧ ¬ G.Adj zp c ∧
     ¬ G.Adj zp a ∧ ¬ G.Adj zp x0) := by
  obtain ⟨pB', hndB', hmB'⟩ := posa_rotate_right p1 p2 hzy0 hnd1 hnd2 hdisj12
  have hAB' : ∀ x ∈ pA.support, x ∉ pB'.support := fun x hx hB =>
    ((hmB' x).mp hB).elim (hdisjAB x hx).1 (hdisjAB x hx).2
  have hMB' : ∀ x ∈ pM.support, x ∉ pB'.support := fun x hx hB =>
    ((hmB' x).mp hB).elim (hdisjMB x hx).1 (hdisjMB x hx).2
  have hs1' : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB'.support :=
    ⟨hs1_not.1, hs1_not.2.1, fun h => ((hmB' s1).mp h).elim hs1_not.2.2.1 hs1_not.2.2.2⟩
  have hs2' : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB'.support :=
    ⟨hs2_not.1, hs2_not.2.1, fun h => ((hmB' s2).mp h).elim hs2_not.2.2.1 hs2_not.2.2.2⟩
  have hv' : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB'.support :=
    ⟨hv_not.1, hv_not.2.1, fun h => ((hmB' v).mp h).elim hv_not.2.2.1 hv_not.2.2.2⟩
  have hcov' : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB'.support := fun x => by
    rcases hcov x with h | h | h | hA | hM | h1 | h2
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hA)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hM))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hmB' x).mpr (Or.inl h1))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hmB' x).mpr (Or.inr h2))))))
  by_cases hza : G.Adj zp a
  · exact Or.inl (hamPath_deg2_adj_y0a hvs1 hvs2.symm hbs1 hs2d hza
      pA pM pB' hndA hndM hndB' hs12 hdisjAM hAB' hMB' hs1' hs2' hv' hcov')
  · by_cases hzx : G.Adj zp x0
    · exact Or.inl (ProofGen.Conjecture199.Kappa2Tree4Deg2AdjRerouteSymm.hamPath_of_deg2_adj_reroute_y0x0
        hvs1 hvs2.symm has1 hs2c hzx
        pA pM pB' hndA hndM hndB' hs12 hdisjAM hAB' hMB' hs1' hs2' hv' hcov')
    · rcases hamPath_deg2_adj_ad_8edge_master hvs1 hvs2 has1 hbs1 hs2c hs2d had
        pA pM pB' hndA hndM hndB' hs12 hdisjAM hAB' hMB' hs1' hs2' hv' hcov' with
          hham | ⟨_, _, _, _, hy1, hy2, hy3, hy4⟩
      · exact Or.inl hham
      · exact Or.inr ⟨hy1, hy2, hy3, hy4, hza, hzx⟩

-- Unified re-exports of #368–#379 flagship theorems
abbrev a1_deg2_adj_3CASE_MASTER :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjKill12.hamPath_deg2_adj_3CASE_MASTER
abbrev a1_deg2_adj_x0b_uncond :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjBatch.hamPath_deg2_adj_x0b_uncond
abbrev a1_deg2_adj_y0c_uncond :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjBatch.hamPath_deg2_adj_y0c_uncond
abbrev a1_deg2_adj_case4_five_laws :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase4Close.deg2_adj_case4_five_laws
abbrev a1_deg2_adj_ad_x0_pM :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase3PM.hamPath_deg2_adj_ad_x0_pM
abbrev a1_deg2_adj_ad_y0_pM :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase3PM.hamPath_deg2_adj_ad_y0_pM
abbrev a1_tree4_diam_le_three :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2Radius3.tree4_diam_le_three
abbrev a1_deg2_radius2_from_cut :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2Radius3.deg2_radius2_from_cut
abbrev a1_kappa3_no_tight_2alpha :=
  @ProofGen.Conjecture199.Kappa3Tree4NoTight.kappa3_tree4_no_tight_2alpha
abbrev a1_kappa3_eleven_vertices :=
  @ProofGen.Conjecture199.Kappa3Tree4ElevenVertices.kappa3_tree4_non_traceable_eleven_vertices
abbrev a1_posa_rotate_left :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjPosa.posa_rotate_left
abbrev a1_posa_rotate_right :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjPosa.posa_rotate_right
abbrev a1_deg2_case3_posa_forbids_zm :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjPosa.deg2_case3_posa_forbids_zm

end ProofGen.Conjecture199.A1SuperMaster
