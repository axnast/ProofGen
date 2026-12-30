import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompMaster
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDom
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomRest
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomU
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomD
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UGrandMaster
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UBuildChain
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2DK1K2Final
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2DK2NoBridge
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjCloseAll
import ProofGen.Conjecture199.Conjecture199Kappa3Tree4Traceable

/-!
# WOWII Conjecture 199 — A.1 Master Assembly Facade (Module #353)

Single unified import & re-export module gathering all verified A.1 closures
(`κ = 2, TreeLe G 4 ⇒ traceable`):

1. **`2`-cut `2`-component classification & closure (`#266, #335, #346`)**:
   - `a1_two_cut_dispatch`: dispatches opposite-domination & same-domination,
     isolating only the both-dominate-one-component case.
2. **`|C1| ≥ 1`, both `s1, s2` dominate `C1` (`#347, #348, #349, #351`)**:
   - `a1_both_dom_C1_traceable`
   - `a1_both_dom_AB_tt`, `a1_both_dom_AB_2c_t`, `a1_both_dom_AB_t_2c`, `a1_both_dom_AB_2c_2c`
   - `a1_three_chain_splice`, `a1_build_s1_p1_s2`
   - `a1_both_dom_D_AD_B_trace`, `a1_both_dom_D_K1K2_bothA_B_trace`
3. **`|C1| = 1, s1 ≁ s2, U ≠ ∅` — 100% CLOSED (`#337–#343`)**:
   - `a1_deg2_U_GRAND_MASTER`, `a1_deg2_U_blocks_chain`
4. **`|C1| = 1, s1 ≁ s2, U = ∅, D ≠ ∅` — 100% CLOSED (`#329–#331, #336, #344`)**:
   - `a1_deg2_D_K1K2_K2_in_D_B_trace`, `a1_deg2_D_A_empty_auto`
   - `a1_deg2_D_K1K2_bothA_B_trace`, `a1_deg2_D_K1K2_K1D_B_two_cliques`
5. **`|C1| = 1, G.Adj s1 s2` (`#332, #333, #345, #350`)**:
   - `a1_deg2_adj_ALL_dispatch`
6. **`κ ≥ 3, TreeLe G 4` (`#312, #352`)**:
   - `a1_kappa3_traceable_of_alpha_le`, `a1_kappa3_non_traceable_exact_bounds`

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.A1MasterAssembly

abbrev a1_two_cut_dispatch :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompMaster.two_cut_two_comps_traceable_or_both_dom_one
abbrev a1_both_dom_C1_traceable :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDom.two_cut_both_dom_C1_traceable
abbrev a1_both_dom_AB_tt :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDom.hamPath_both_dom_C1_AB_tt
abbrev a1_both_dom_AB_2c_t :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDom.hamPath_both_dom_C1_AB_2c_t
abbrev a1_both_dom_AB_t_2c :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomRest.hamPath_both_dom_C1_AB_t_2c
abbrev a1_both_dom_AB_2c_2c :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomRest.hamPath_both_dom_C1_AB_2c_2c
abbrev a1_three_chain_splice :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomU.hamPath_three_chain_splice
abbrev a1_build_s1_p1_s2 :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomU.build_s1_p1_s2
abbrev a1_both_dom_D_AD_B_trace :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomD.hamPath_both_dom_C1_D_AD_B_trace
abbrev a1_both_dom_D_K1K2_bothA_B_trace :=
  @ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomD.hamPath_both_dom_C1_D_K1K2_bothA_B_trace
abbrev a1_deg2_U_GRAND_MASTER :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2UGrandMaster.hamPath_of_deg2_U_GRAND_MASTER
abbrev a1_deg2_U_blocks_chain :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2UBuildChain.deg2_U_blocks_chain
abbrev a1_deg2_D_K1K2_K2_in_D_B_trace :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2DK2NoBridge.hamPath_of_deg2_D_AD_K1K2_K2_in_D_B_trace
abbrev a1_deg2_D_A_empty_auto :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2DK2NoBridge.hamPath_of_deg2_D_A_empty_auto
abbrev a1_deg2_D_K1K2_bothA_B_trace :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2DK1K2Final.hamPath_of_deg2_D_AD_K1K2_bothA_B_trace
abbrev a1_deg2_D_K1K2_K1D_B_two_cliques :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2DK1K2Final.hamPath_of_deg2_D_AD_K1K2_K1D_B_two_cliques
abbrev a1_deg2_adj_ALL_dispatch :=
  @ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCloseAll.hamPath_of_deg2_adj_ALL_dispatch
abbrev a1_kappa3_traceable_of_alpha_le :=
  @ProofGen.Conjecture199.Kappa3Tree4Traceable.kappa3_tree4_traceable_of_alpha_le_kappa_add_one
abbrev a1_kappa3_non_traceable_exact_bounds :=
  @ProofGen.Conjecture199.Kappa3Tree4Traceable.kappa3_tree4_non_traceable_exact_bounds

end ProofGen.Conjecture199.A1MasterAssembly
