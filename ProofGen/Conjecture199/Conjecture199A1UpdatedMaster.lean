import ProofGen.Conjecture199.Conjecture199A1MasterAssembly
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjAdMaster
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjAbCdClose
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomUAuto
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomDAuto
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomDFinal
import ProofGen.Conjecture199.Conjecture199Kappa3Tree4AntiEdge

/-!
# WOWII Conjecture 199 — A.1 Updated Master Facade (Module #364)

Single unified import & re-export module covering all **91 verified A.1 modules
(`#273–#363`, 201/201 audited theorems)**:

1. **Updated `|C1| = 1, G.Adj s1 s2` closures (`#350, #354, #359, #363`)**:
   - `a1_deg2_adj_ad_8edge_master` (all `2 × 4 = 8` `{x0, y0}–{s1, s2, b, c}` edges under `a ~ d`)
   - `a1_deg2_adj_ab_cd_4edge_master` (all `4` `{x0, y0}–{s1, s2}` edges under `a ~ b ∧ c ~ d`)
2. **Complete `|C1| ≥ 1, both s1, s2 dominate C1` closures (`#347–#349, #351, #355, #360–#362`)**:
   - `a1_both_dom_U_auto` (zero-path-hypothesis `U ≠ ∅` closure)
   - `a1_both_dom_D_B_empty_conn`, `a1_both_dom_D_B_empty_K1K2`,
     `a1_both_dom_D_K1K2_K2D_B_trace`, `a1_both_dom_D_K1K2_K1D_B_2cliques`,
     `a1_both_dom_D_AD_2cliques_B_2cliques`
3. **Sharpened `κ ≥ 3, TreeLe G 4` structural laws (`#356–#358`)**:
   - `a1_tree4_edge_symdiff_le_two` (`|N_I(r1) △ N_I(r2)| ≤ 2`)
   - `a1_kappa_tree4_double_count` (`κ·α ≤ 3·(n - α)`)
   - `a1_kappa3_ten_vertices` (`2·α ≤ n ∧ 10 ≤ n`)
   - `a1_kappa4_fourteen_vertices` (`6 ≤ α ∧ 7·α ≤ 3·n ∧ 14 ≤ n`)
   - `a1_tree4_p5_on_R_forces_hit`
   - `a1_tree4_no_edge_of_disjoint_ge3`

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.A1UpdatedMaster

abbrev a1_deg2_adj_ad_8edge_master :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAdMaster.hamPath_deg2_adj_ad_8edge_master
abbrev a1_deg2_adj_ab_cd_4edge_master :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAbCdClose.hamPath_deg2_adj_ab_cd_4edge_master
abbrev a1_both_dom_U_auto :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomUAuto.hamPath_both_dom_C1_U_auto
abbrev a1_both_dom_D_B_empty_conn :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomDAuto.hamPath_both_dom_C1_D_B_empty_conn
abbrev a1_both_dom_D_B_empty_K1K2 :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomDAuto.hamPath_both_dom_C1_D_B_empty_K1K2
abbrev a1_both_dom_D_K1K2_K2D_B_trace :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomDAuto.hamPath_both_dom_C1_D_K1K2_K2D_B_trace
abbrev a1_both_dom_D_K1K2_K1D_B_2cliques :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomDFinal.hamPath_both_dom_C1_D_K1K2_K1D_B_2cliques
abbrev a1_both_dom_D_AD_2cliques_B_2cliques :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomDFinal.hamPath_both_dom_C1_D_AD_2cliques_B_2cliques
abbrev a1_tree4_edge_symdiff_le_two :=
  @ProofGen.Conjecture199.Kappa3Tree4SymDiff.tree4_edge_symdiff_le_two
abbrev a1_kappa_tree4_double_count :=
  @ProofGen.Conjecture199.Kappa3Tree4DoubleCount.kappa_tree4_indep_double_count
abbrev a1_kappa3_ten_vertices :=
  @ProofGen.Conjecture199.Kappa3Tree4DoubleCount.kappa3_tree4_non_traceable_ten_vertices
abbrev a1_kappa4_fourteen_vertices :=
  @ProofGen.Conjecture199.Kappa3Tree4AntiEdge.kappa4_tree4_non_traceable_fourteen_vertices
abbrev a1_tree4_p5_on_R_forces_hit :=
  @ProofGen.Conjecture199.Kappa3Tree4DoubleCount.tree4_p5_on_R_forces_hit
abbrev a1_tree4_no_edge_of_disjoint_ge3 :=
  @ProofGen.Conjecture199.Kappa3Tree4AntiEdge.tree4_no_edge_in_R_of_disjoint_nbrs_ge_three

end ProofGen.Conjecture199.A1UpdatedMaster
