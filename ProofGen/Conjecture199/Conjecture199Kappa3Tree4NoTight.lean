import ProofGen.Conjecture199.Conjecture199Kappa3Tree4MaxDeg

/-!
# WOWII Conjecture 199 — A.1: Complete Elimination of the Tight Case `2α = n` for `κ ≥ 3, TreeLe G 4` (Module #369)

Proves a **100% unconditional contradiction** for ANY `3`-connected `TreeLe G 4` graph
with `α(G) ≥ 5` (in fact `α(G) ≥ 5` gives `|I \ U| ≥ 1`) achieving the tight double-counting
bound `2 · α(G) = |V|`:

1. **`kappa3_tree4_tight_inter_ne_one`**:
   For ALL `r1, r2 ∈ R = V \ I`, **`|N_I(r1) ∩ N_I(r2)| ≠ 1`**!
   - If `¬ G.Adj r1 r2`, `{b, r1, a, r2, d}` is an induced `P₅` (contradicts `TreeLe G 4`).
   - If `G.Adj r1 r2`, `#366` gives `|N_I(r1) ∩ N_I(r2)| ∈ {2, 3}`.
2. **`kappa3_tree4_no_tight_2alpha`**:
   **`3 ≤ κ(G) → TreeLe G 4 → 5 ≤ α(G) → 2 * α(G) < |V|`** (strict inequality!).
   Proof by cases on `S = N_I(r1)` (`|S| = 3`):
   - **Case A** (all `r ∈ R` hitting `S` have `N_I(r) = S`): `S ∪ {r : N_I(r) = S}` is a
     disconnected component of size `6 < |V|`, contradicting `G.Connected`.
   - **Case B1** (`N_I(r2) ≠ S`, `U = S ∪ N_I(r2)` of size `4`, all `r ∈ R` hitting `U`
     have `N_I(r) ⊆ U`): `U ∪ {r : N_I(r) ⊆ U}` is a disconnected component of size `8 < |V|`,
     contradicting `G.Connected`.
   - **Case B2** (`r3 ∈ R` hits `U` and contains `e ∈ I \ U`): forces `N_I(r3) = {a, b, e}`,
     so `N_R(a) = N_R(b) = {r1, r2, r3}`; then `c` has a second neighbor `r4 ∈ R \ {r1, r2, r3}`,
     giving `N_I(r4) ∩ N_I(r1) = {c}` (cardinality `1`), contradicting (1)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4NoTight

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa3Tree4SymDiff
open ProofGen.Conjecture199.Kappa3Tree4MaxDeg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. No two `r1, r2 ∈ R` can share exactly one neighbor in `I` when `2·α = n` (Module #369).** -/
theorem kappa3_tree4_tight_inter_ne_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hIcard : I.card = G.indepNum)
    (htight : 2 * G.indepNum = Fintype.card V)
    {r1 r2 : V} (hr1I : r1 ∉ I) (hr2I : r2 ∉ I) :
    (I.filter (G.Adj r1) ∩ I.filter (G.Adj r2)).card ≠ 1 := by
  intro h1
  have hr12_ne : r1 ≠ r2 := by
    intro he; subst he
    have hc := (kappa3_tree4_tight_3reg_I_and_R hG hκ3 htree hI hIcard htight).2 r1
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r1, hr1I⟩)
    rw [Finset.inter_self, hc] at h1; omega
  by_cases hadj : G.Adj r1 r2
  · rcases kappa3_tree4_tight_edge_twin_or_shared2 hG hκ3 htree hI hIcard htight hr1I hr2I hadj with
      heq | ⟨hc2, _, _⟩
    · have hc := (kappa3_tree4_tight_3reg_I_and_R hG hκ3 htree hI hIcard htight).2 r1
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r1, hr1I⟩)
      rw [heq] at h1
      have hc2 := (kappa3_tree4_tight_3reg_I_and_R hG hκ3 htree hI hIcard htight).2 r2
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r2, hr2I⟩)
      rw [Finset.inter_self, hc2] at h1; omega
    · omega
  · obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp h1
    have ha_mem : a ∈ I.filter (G.Adj r1) ∩ I.filter (G.Adj r2) := by rw [haEq]; simp
    have haI : a ∈ I := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_mem).1).1
    have har1 : G.Adj r1 a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_mem).1).2
    have har2 : G.Adj r2 a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_mem).2).2
    have hN1 := (kappa3_tree4_tight_3reg_I_and_R hG hκ3 htree hI hIcard htight).2 r1
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r1, hr1I⟩)
    have hN2 := (kappa3_tree4_tight_3reg_I_and_R hG hκ3 htree hI hIcard htight).2 r2
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r2, hr2I⟩)
    have hb_ex : ∃ b ∈ I.filter (G.Adj r1), b ≠ a := by
      have hne : (I.filter (G.Adj r1) \ {a}).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (by simp [Finset.mem_inter.mp ha_mem])]; simp [hN1])
      obtain ⟨b, hb⟩ := hne
      exact ⟨b, (Finset.mem_sdiff.mp hb).1, by simpa using (Finset.mem_sdiff.mp hb).2⟩
    have hd_ex : ∃ d ∈ I.filter (G.Adj r2), d ≠ a := by
      have hne : (I.filter (G.Adj r2) \ {a}).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (by simp [Finset.mem_inter.mp ha_mem])]; simp [hN2])
      obtain ⟨d, hd⟩ := hne
      exact ⟨d, (Finset.mem_sdiff.mp hd).1, by simpa using (Finset.mem_sdiff.mp hd).2⟩
    obtain ⟨b, hb1, hba⟩ := hb_ex
    obtain ⟨d, hd2, hda⟩ := hd_ex
    have hbI : b ∈ I := (Finset.mem_filter.mp hb1).1
    have hbr1 : G.Adj b r1 := (Finset.mem_filter.mp hb1).2.symm
    have hdI : d ∈ I := (Finset.mem_filter.mp hd2).1
    have hdr2 : G.Adj r2 d := (Finset.mem_filter.mp hd2).2
    have hbr2 : ¬ G.Adj b r2 := fun h => by
      have hm : b ∈ I.filter (G.Adj r1) ∩ I.filter (G.Adj r2) :=
        Finset.mem_inter.mpr ⟨hb1, Finset.mem_filter.mpr ⟨hbI, h.symm⟩⟩
      rw [haEq, Finset.mem_singleton] at hm; exact hba hm
    have hdr1 : ¬ G.Adj r1 d := fun h => by
      have hm : d ∈ I.filter (G.Adj r1) ∩ I.filter (G.Adj r2) :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hdI, h⟩, hd2⟩
      rw [haEq, Finset.mem_singleton] at hm; exact hda hm
    have hbd : b ≠ d := fun he => hbr2 (he ▸ hdr2.symm)
    have hba' : b ≠ a := hba
    have hda' : d ≠ a := hda
    exact no_induced_p5_of_tree_le_4 htree
      (v0 := b) (v1 := r1) (v2 := a) (v3 := r2) (v4 := d)
      hbr1 har1 har2.symm hdr2
      (fun h => hI hbI haI hba' h)
      hbr2
      (fun h => hI hbI hdI hbd h)
      hadj
      hdr1
      (fun h => hI haI hdI hda'.symm h)
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        exact ⟨⟨fun h : b = r1 => hr1I (h ▸ hbI), hba',
                fun h : b = r2 => hr2I (h ▸ hbI), hbd⟩,
               ⟨fun h : r1 = a => hr1I (h ▸ haI), hr12_ne,
                fun h : r1 = d => hr1I (h ▸ hdI)⟩,
               ⟨fun h : a = r2 => hr2I (h ▸ haI), hda'.symm⟩,
               ⟨fun h : r2 = d => hr2I (h ▸ hdI), not_false⟩⟩)

/-- **2. No `3`-connected `TreeLe G 4` graph with `α(G) ≥ 5` can achieve `2·α(G) = |V|` (Module #369).** -/
theorem kappa3_tree4_no_tight_2alpha {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (htree : TreeLe G 4) (hα5 : 5 ≤ G.indepNum) :
    2 * G.indepNum ≠ Fintype.card V := by
  intro htight
  obtain ⟨I, hI, hIcard⟩ := G.exists_isNIndepSet_indepNum
  let R : Finset V := Finset.univ \ I
  have ⟨hregI, hregR⟩ := kappa3_tree4_tight_3reg_I_and_R hG hκ3 htree hI hIcard htight
  have hinter_ne1 : ∀ {r1 r2 : V}, r1 ∈ R → r2 ∈ R →
      (I.filter (G.Adj r1) ∩ I.filter (G.Adj r2)).card ≠ 1 := fun hr1 hr2 =>
    kappa3_tree4_tight_inter_ne_one hG hκ3 htree hI hIcard htight
      (Finset.mem_sdiff.mp hr1).2 (Finset.mem_sdiff.mp hr2).2
  have hR_ne : R.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : R.card = Fintype.card V - I.card := by
      change (Finset.univ \ I).card = Fintype.card V - I.card
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
    omega
  obtain ⟨r1, hr1R⟩ := hR_ne
  let S : Finset V := I.filter (G.Adj r1)
  have hS_card : S.card = 3 := hregR r1 hr1R
  have hS_sub : S ⊆ I := Finset.filter_subset _ _
  -- Helper: if `T ⊆ I` is strictly smaller than `I` and every `r ∈ R` hitting `T` has `N_I(r) ⊆ T`,
  -- then `T ∪ {r ∈ R | N_I(r) ⊆ T}` is a proper clopen union, contradicting `G.Connected`.
  have hno_closed : ∀ T : Finset V, T ⊆ I → T.Nonempty → T.card < I.card →
      (∀ r ∈ R, (I.filter (G.Adj r) ∩ T).Nonempty → I.filter (G.Adj r) ⊆ T) → False := by
    intro T hTI hTne hTlt hclosed
    let TR : Finset V := R.filter (fun r => I.filter (G.Adj r) ⊆ T)
    let C : Set V := (T ∪ TR : Finset V)
    obtain ⟨t0, ht0T⟩ := hTne
    obtain ⟨z, hzI, hzT⟩ := Finset.exists_mem_notMem_of_card_lt_card hTlt
    have ht0C : t0 ∈ C := Finset.mem_union_left _ ht0T
    have hzC : z ∉ C := by
      intro h
      rcases Finset.mem_union.mp h with hzT' | hzTR
      · exact hzT hzT'
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzTR).1).2 hzI
    obtain ⟨p⟩ := hG.preconnected t0 z
    have hstep : ∀ {x y : V} (q : G.Walk x y), x ∈ C → y ∈ C := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons u v w huv _ ih =>
        intro huC
        apply ih
        rcases Finset.mem_union.mp huC with huT | huTR
        · -- u ∈ T, so v ∉ I (since I indep), hence v ∈ R and hits u ∈ T
          have hvI : v ∉ I := fun h => hI (hTI huT) h (G.ne_of_adj huv) huv
          have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩
          have hhit : (I.filter (G.Adj v) ∩ T).Nonempty :=
            ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hTI huT, huv.symm⟩, huT⟩⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, hclosed v hvR hhit⟩)
        · -- u ∈ TR ⊆ R with N_I(u) ⊆ T
          have huR : u ∈ R := (Finset.mem_filter.mp huTR).1
          have huSub : I.filter (G.Adj u) ⊆ T := (Finset.mem_filter.mp huTR).2
          by_cases hvI : v ∈ I
          · exact Finset.mem_union_left _ (huSub (Finset.mem_filter.mpr ⟨hvI, huv⟩))
          · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩
            rcases kappa3_tree4_tight_edge_twin_or_shared2 hG hκ3 htree hI hIcard htight
                (Finset.mem_sdiff.mp huR).2 hvI huv with heq | ⟨hc2, _, _⟩
            · have hhit : (I.filter (G.Adj v) ∩ T).Nonempty := by
                rw [← heq]
                have hne : (I.filter (G.Adj u)).Nonempty :=
                  Finset.card_pos.mp (by rw [hregR u huR]; omega)
                obtain ⟨w, hw⟩ := hne
                exact ⟨w, Finset.mem_inter.mpr ⟨hw, huSub hw⟩⟩
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, hclosed v hvR hhit⟩)
            · have hhit : (I.filter (G.Adj v) ∩ T).Nonempty := by
                have hne : (I.filter (G.Adj u) ∩ I.filter (G.Adj v)).Nonempty :=
                  Finset.card_pos.mp (by omega)
                obtain ⟨w, hw⟩ := hne
                exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2,
                  huSub (Finset.mem_inter.mp hw).1⟩⟩
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, hclosed v hvR hhit⟩)
    exact hzC (hstep p ht0C)
  -- Case A vs Case B
  by_cases hA : ∀ r ∈ R, (I.filter (G.Adj r) ∩ S).Nonempty → I.filter (G.Adj r) ⊆ S
  · exact hno_closed S hS_sub (Finset.card_pos.mp (by omega)) (by omega) hA
  · push Not at hA
    obtain ⟨r2, hr2R, hhit2, hnotSub2⟩ := hA
    have hcard_inter12 : (S ∩ I.filter (G.Adj r2)).card = 2 := by
      have hge : 1 ≤ (S ∩ I.filter (G.Adj r2)).card := by
        rw [Finset.inter_comm]; exact Finset.card_pos.mpr hhit2
      have hne1 : (S ∩ I.filter (G.Adj r2)).card ≠ 1 := hinter_ne1 hr1R hr2R
      have hle : (S ∩ I.filter (G.Adj r2)).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans hS_card.le
      have hne3 : (S ∩ I.filter (G.Adj r2)).card ≠ 3 := by
        intro h3
        have hEq : S ∩ I.filter (G.Adj r2) = I.filter (G.Adj r2) :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h3, hregR r2 hr2R])
        exact hnotSub2 (hEq ▸ Finset.inter_subset_left)
      omega
    let U : Finset V := S ∪ I.filter (G.Adj r2)
    have hU_sub : U ⊆ I := Finset.union_subset hS_sub (Finset.filter_subset _ _)
    have hU_card : U.card = 4 := by
      have h := Finset.card_union_add_card_inter S (I.filter (G.Adj r2))
      change U.card + (S ∩ I.filter (G.Adj r2)).card = S.card + (I.filter (G.Adj r2)).card at h
      rw [hS_card, hregR r2 hr2R, hcard_inter12] at h
      omega
    -- Case B1 vs Case B2
    by_cases hB1 : ∀ r ∈ R, (I.filter (G.Adj r) ∩ U).Nonempty → I.filter (G.Adj r) ⊆ U
    · exact hno_closed U hU_sub (Finset.card_pos.mp (by omega)) (by omega) hB1
    · push Not at hB1
      obtain ⟨r3, hr3R, hhit3, hnotSub3⟩ := hB1
      let P : Finset V := S ∩ I.filter (G.Adj r2)
      have hP_card : P.card = 2 := hcard_inter12
      -- Extract the unique c ∈ S \ P and d ∈ N_I(r2) \ P
      have hSc_card : (S \ P).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hS_card, hP_card]
      obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hSc_card
      have hcS : c ∈ S := (Finset.mem_sdiff.mp (by rw [hcEq]; simp : c ∈ S \ P)).1
      have hcP : c ∉ P := (Finset.mem_sdiff.mp (by rw [hcEq]; simp : c ∈ S \ P)).2
      have hS_eq : S = insert c P := by
        ext x; constructor
        · intro hx
          by_cases hxP : x ∈ P
          · exact Finset.mem_insert_of_mem hxP
          · have : x ∈ S \ P := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
            rw [hcEq, Finset.mem_singleton] at this; exact Finset.mem_insert.mpr (Or.inl this)
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | hxP
          · exact hcS
          · exact (Finset.mem_inter.mp hxP).1
      have hN2d_card : (I.filter (G.Adj r2) \ P).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hregR r2 hr2R, hP_card]
      obtain ⟨d, hdEq⟩ := Finset.card_eq_one.mp hN2d_card
      have hdN2 : d ∈ I.filter (G.Adj r2) := (Finset.mem_sdiff.mp (by rw [hdEq]; simp : d ∈ _ \ P)).1
      have hdP : d ∉ P := (Finset.mem_sdiff.mp (by rw [hdEq]; simp : d ∈ _ \ P)).2
      have hN2_eq : I.filter (G.Adj r2) = insert d P := by
        ext x; constructor
        · intro hx
          by_cases hxP : x ∈ P
          · exact Finset.mem_insert_of_mem hxP
          · have : x ∈ I.filter (G.Adj r2) \ P := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
            rw [hdEq, Finset.mem_singleton] at this; exact Finset.mem_insert.mpr (Or.inl this)
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | hxP
          · exact hdN2
          · exact (Finset.mem_inter.mp hxP).2
      -- Show P ⊆ N_I(r3)
      have hP_sub3 : P ⊆ I.filter (G.Adj r3) := by
        have hN3_card : (I.filter (G.Adj r3)).card = 3 := hregR r3 hr3R
        obtain ⟨e, he3, heU⟩ := Finset.not_subset.mp hnotSub3
        have heS : e ∉ S := fun h => heU (Finset.mem_union_left _ h)
        have heN2 : e ∉ I.filter (G.Adj r2) := fun h => heU (Finset.mem_union_right _ h)
        have hle2_S : (S ∩ I.filter (G.Adj r3)).card ≤ 2 := by
          have hsub : S ∩ I.filter (G.Adj r3) ⊆ (I.filter (G.Adj r3)).erase e := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => heS (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem he3, hN3_card])
        have hle2_N2 : (I.filter (G.Adj r2) ∩ I.filter (G.Adj r3)).card ≤ 2 := by
          have hsub : I.filter (G.Adj r2) ∩ I.filter (G.Adj r3) ⊆ (I.filter (G.Adj r3)).erase e := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => heN2 (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem he3, hN3_card])
        have hhitS_or_N2 : (S ∩ I.filter (G.Adj r3)).Nonempty ∨
            (I.filter (G.Adj r2) ∩ I.filter (G.Adj r3)).Nonempty := by
          obtain ⟨u, hu⟩ := hhit3
          rcases Finset.mem_union.mp (Finset.mem_inter.mp hu).2 with huS | huN2
          · exact Or.inl ⟨u, Finset.mem_inter.mpr ⟨huS, (Finset.mem_inter.mp hu).1⟩⟩
          · exact Or.inr ⟨u, Finset.mem_inter.mpr ⟨huN2, (Finset.mem_inter.mp hu).1⟩⟩
        have hP_from_S : (S ∩ I.filter (G.Adj r3)).card = 2 → P ⊆ I.filter (G.Adj r3) := by
          intro h2
          by_contra hnot
          obtain ⟨a, haP, ha3⟩ := Finset.not_subset.mp hnot
          have hc3 : c ∈ I.filter (G.Adj r3) := by
            by_contra hc3'
            have hsub : S ∩ I.filter (G.Adj r3) ⊆ P.erase a := fun x hx => by
              have hxS := (Finset.mem_inter.mp hx).1
              have hx3 := (Finset.mem_inter.mp hx).2
              rw [hS_eq] at hxS
              rcases Finset.mem_insert.mp hxS with rfl | hxP
              · exact (hc3' hx3).elim
              · exact Finset.mem_erase.mpr ⟨fun h => ha3 (h ▸ hx3), hxP⟩
            have := Finset.card_le_card hsub
            rw [h2, Finset.card_erase_of_mem haP, hP_card] at this; omega
          have hP_other : (P.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haP, hP_card]; omega)
          obtain ⟨b, hbPa⟩ := hP_other
          have hbP : b ∈ P := (Finset.mem_erase.mp hbPa).2
          have hb3 : b ∈ I.filter (G.Adj r3) := by
            by_contra hb3'
            have hsub : S ∩ I.filter (G.Adj r3) ⊆ {c} := fun x hx => by
              have hxS := (Finset.mem_inter.mp hx).1
              have hx3 := (Finset.mem_inter.mp hx).2
              rw [hS_eq] at hxS
              rcases Finset.mem_insert.mp hxS with rfl | hxP
              · simp
              · by_cases hxa : x = a
                · exact (ha3 (hxa ▸ hx3)).elim
                · have hxb : x = b := by
                    have hsub2 : ({a, b} : Finset V) ⊆ P := by
                      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                      rcases hy with rfl | rfl <;> assumption
                    have hEq2 : ({a, b} : Finset V) = P :=
                      Finset.eq_of_subset_of_card_le hsub2 (by
                        rw [Finset.card_pair (Finset.mem_erase.mp hbPa).1.symm, hP_card])
                    rw [← hEq2] at hxP
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
                    exact hxP.resolve_left hxa
                  exact (hb3' (hxb ▸ hx3)).elim
            have := Finset.card_le_card hsub; simp [h2] at this
          have hN2_3 : I.filter (G.Adj r2) ∩ I.filter (G.Adj r3) = {b} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton]; constructor
            · rintro ⟨hxN2, hx3⟩
              rw [hN2_eq] at hxN2
              rcases Finset.mem_insert.mp hxN2 with rfl | hxP
              · -- x = d ∈ N_I(r3) would make N_I(r3) = {c, b, x} ⊆ U, contradicting e ∉ U
                have hsub3 : ({c, b, x} : Finset V) ⊆ I.filter (G.Adj r3) := by
                  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl | rfl <;> assumption
                have hcb : c ≠ b := fun h => hcP (h ▸ hbP)
                have hcx : c ≠ x := fun h => hcP (Finset.mem_inter.mpr ⟨hcS, h ▸ hdN2⟩)
                have hbx : b ≠ x := fun h => hdP (h ▸ hbP)
                have hEq3 : ({c, b, x} : Finset V) = I.filter (G.Adj r3) :=
                  Finset.eq_of_subset_of_card_le hsub3 (by
                    rw [Finset.card_insert_of_notMem (by simp [hcb, hcx]),
                        Finset.card_pair hbx, hN3_card])
                have he_in : e ∈ ({c, b, x} : Finset V) := hEq3 ▸ he3
                simp only [Finset.mem_insert, Finset.mem_singleton] at he_in
                rcases he_in with rfl | rfl | rfl
                · exact (heS hcS).elim
                · exact (heS (Finset.mem_inter.mp hbP).1).elim
                · exact (heN2 hdN2).elim
              · by_cases hxa : x = a
                · exact (ha3 (hxa ▸ hx3)).elim
                · have hsub2 : ({a, b} : Finset V) ⊆ P := by
                    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with rfl | rfl <;> assumption
                  have hEq2 : ({a, b} : Finset V) = P :=
                    Finset.eq_of_subset_of_card_le hsub2 (by
                      rw [Finset.card_pair (Finset.mem_erase.mp hbPa).1.symm, hP_card])
                  rw [← hEq2] at hxP
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
                  exact hxP.resolve_left hxa
            · rintro rfl; exact ⟨(Finset.mem_inter.mp hbP).2, hb3⟩
          exact hinter_ne1 hr2R hr3R (by rw [hN2_3]; simp)
        have hP_from_N2 : (I.filter (G.Adj r2) ∩ I.filter (G.Adj r3)).card = 2 → P ⊆ I.filter (G.Adj r3) := by
          intro h2
          by_contra hnot
          obtain ⟨a, haP, ha3⟩ := Finset.not_subset.mp hnot
          have hd3 : d ∈ I.filter (G.Adj r3) := by
            by_contra hd3'
            have hsub : I.filter (G.Adj r2) ∩ I.filter (G.Adj r3) ⊆ P.erase a := fun x hx => by
              have hxN2 := (Finset.mem_inter.mp hx).1
              have hx3 := (Finset.mem_inter.mp hx).2
              rw [hN2_eq] at hxN2
              rcases Finset.mem_insert.mp hxN2 with rfl | hxP
              · exact (hd3' hx3).elim
              · exact Finset.mem_erase.mpr ⟨fun h => ha3 (h ▸ hx3), hxP⟩
            have := Finset.card_le_card hsub
            rw [h2, Finset.card_erase_of_mem haP, hP_card] at this; omega
          have hP_other : (P.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haP, hP_card]; omega)
          obtain ⟨b, hbPa⟩ := hP_other
          have hbP : b ∈ P := (Finset.mem_erase.mp hbPa).2
          have hb3 : b ∈ I.filter (G.Adj r3) := by
            by_contra hb3'
            have hsub : I.filter (G.Adj r2) ∩ I.filter (G.Adj r3) ⊆ {d} := fun x hx => by
              have hxN2 := (Finset.mem_inter.mp hx).1
              have hx3 := (Finset.mem_inter.mp hx).2
              rw [hN2_eq] at hxN2
              rcases Finset.mem_insert.mp hxN2 with rfl | hxP
              · simp
              · by_cases hxa : x = a
                · exact (ha3 (hxa ▸ hx3)).elim
                · have hsub2 : ({a, b} : Finset V) ⊆ P := by
                    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with rfl | rfl <;> assumption
                  have hEq2 : ({a, b} : Finset V) = P :=
                    Finset.eq_of_subset_of_card_le hsub2 (by
                      rw [Finset.card_pair (Finset.mem_erase.mp hbPa).1.symm, hP_card])
                  rw [← hEq2] at hxP
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
                  exact (hb3' (hxP.resolve_left hxa ▸ hx3)).elim
            have := Finset.card_le_card hsub; simp [h2] at this
          have hS_3 : S ∩ I.filter (G.Adj r3) = {b} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton]; constructor
            · rintro ⟨hxS, hx3⟩
              rw [hS_eq] at hxS
              rcases Finset.mem_insert.mp hxS with rfl | hxP
              · have hsub3 : ({d, b, x} : Finset V) ⊆ I.filter (G.Adj r3) := by
                  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl | rfl <;> assumption
                have hdb : d ≠ b := fun h => hdP (h ▸ hbP)
                have hdx : d ≠ x := fun h => hdP (Finset.mem_inter.mpr ⟨h ▸ hcS, hdN2⟩)
                have hbx : b ≠ x := fun h => hcP (h ▸ hbP)
                have hEq3 : ({d, b, x} : Finset V) = I.filter (G.Adj r3) :=
                  Finset.eq_of_subset_of_card_le hsub3 (by
                    rw [Finset.card_insert_of_notMem (by simp [hdb, hdx]),
                        Finset.card_pair hbx, hN3_card])
                have he_in : e ∈ ({d, b, x} : Finset V) := hEq3 ▸ he3
                simp only [Finset.mem_insert, Finset.mem_singleton] at he_in
                rcases he_in with rfl | rfl | rfl
                · exact (heN2 hdN2).elim
                · exact (heS (Finset.mem_inter.mp hbP).1).elim
                · exact (heS hcS).elim
              · by_cases hxa : x = a
                · exact (ha3 (hxa ▸ hx3)).elim
                · have hsub2 : ({a, b} : Finset V) ⊆ P := by
                    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with rfl | rfl <;> assumption
                  have hEq2 : ({a, b} : Finset V) = P :=
                    Finset.eq_of_subset_of_card_le hsub2 (by
                      rw [Finset.card_pair (Finset.mem_erase.mp hbPa).1.symm, hP_card])
                  rw [← hEq2] at hxP
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
                  exact hxP.resolve_left hxa
            · rintro rfl; exact ⟨(Finset.mem_inter.mp hbP).1, hb3⟩
          exact hinter_ne1 hr1R hr3R (by rw [hS_3]; simp)
        rcases hhitS_or_N2 with hS_ne | hN2_ne
        · have hge : 1 ≤ (S ∩ I.filter (G.Adj r3)).card := Finset.card_pos.mpr hS_ne
          have hne1 : (S ∩ I.filter (G.Adj r3)).card ≠ 1 := hinter_ne1 hr1R hr3R
          exact hP_from_S (by omega)
        · have hge : 1 ≤ (I.filter (G.Adj r2) ∩ I.filter (G.Adj r3)).card := Finset.card_pos.mpr hN2_ne
          have hne1 : (I.filter (G.Adj r2) ∩ I.filter (G.Adj r3)).card ≠ 1 := hinter_ne1 hr2R hr3R
          exact hP_from_N2 (by omega)
      -- Final contradiction: N_R(a) = N_R(b) = {r1, r2, r3}, so c's second neighbor r4 hits S in {c}!
      have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haP⟩ := hP_ne
      have hr12 : r1 ≠ r2 := fun h => hnotSub2 (h ▸ Finset.Subset.rfl)
      have hr13 : r1 ≠ r3 := fun h => hnotSub3 (h ▸ Finset.subset_union_left)
      have hr23 : r2 ≠ r3 := fun h => hnotSub3 (h ▸ Finset.subset_union_right)
      have hNR_eq : ∀ x ∈ P, R.filter (G.Adj x) = {r1, r2, r3} := fun x hxP => by
        have hxI : x ∈ I := (Finset.mem_inter.mp hxP).1 |> fun h => (Finset.mem_filter.mp h).1
        have hsub : ({r1, r2, r3} : Finset V) ⊆ R.filter (G.Adj x) := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hr1R, (Finset.mem_filter.mp (Finset.mem_inter.mp hxP).1).2.symm⟩
          · exact Finset.mem_filter.mpr ⟨hr2R, (Finset.mem_filter.mp (Finset.mem_inter.mp hxP).2).2.symm⟩
          · exact Finset.mem_filter.mpr ⟨hr3R, (Finset.mem_filter.mp (hP_sub3 hxP)).2.symm⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_insert_of_notMem (by simp [hr12, hr13]),
              Finset.card_pair hr23, hregI x hxI])).symm
      have hcI : c ∈ I := (Finset.mem_filter.mp hcS).1
      have hcr1 : r1 ∈ R.filter (G.Adj c) := Finset.mem_filter.mpr ⟨hr1R, (Finset.mem_filter.mp hcS).2.symm⟩
      have hr4_ex : (R.filter (G.Adj c) \ {r1}).Nonempty := by
        have hc_deg : (R.filter (G.Adj c)).card = 3 := hregI c hcI
        exact Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (by simp [hcr1])]; simp [hc_deg])
      obtain ⟨r4, hr4⟩ := hr4_ex
      have hr4R : r4 ∈ R := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr4).1).1
      have hr4c : G.Adj r4 c := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr4).1).2.symm
      have hr41 : r4 ≠ r1 := by simpa using (Finset.mem_sdiff.mp hr4).2
      have hc_not_r2 : c ∉ I.filter (G.Adj r2) := fun h => hcP (Finset.mem_inter.mpr ⟨hcS, h⟩)
      have hc_not_r3 : c ∉ I.filter (G.Adj r3) := fun h => by
        have hsub3 : insert c P ⊆ I.filter (G.Adj r3) := Finset.insert_subset h hP_sub3
        have hEq3 : S = I.filter (G.Adj r3) := by
          rw [hS_eq]; exact Finset.eq_of_subset_of_card_le hsub3 (by rw [hregR r3 hr3R, ← hS_eq, hS_card])
        exact hnotSub3 (hEq3 ▸ Finset.subset_union_left)
      have hr42 : r4 ≠ r2 := fun h => hc_not_r2 (Finset.mem_filter.mpr ⟨hcI, h ▸ hr4c⟩)
      have hr43 : r4 ≠ r3 := fun h => hc_not_r3 (Finset.mem_filter.mpr ⟨hcI, h ▸ hr4c⟩)
      have hinter14 : S ∩ I.filter (G.Adj r4) = {c} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]; constructor
        · rintro ⟨hxS, hx4⟩
          rw [hS_eq] at hxS
          rcases Finset.mem_insert.mp hxS with rfl | hxP
          · rfl
          · have hr4_in : r4 ∈ R.filter (G.Adj x) :=
              Finset.mem_filter.mpr ⟨hr4R, (Finset.mem_filter.mp hx4).2.symm⟩
            rw [hNR_eq x hxP] at hr4_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr4_in
            rcases hr4_in with h | h | h <;> [exact (hr41 h).elim; exact (hr42 h).elim; exact (hr43 h).elim]
        · rintro rfl; exact ⟨hcS, Finset.mem_filter.mpr ⟨hcI, hr4c⟩⟩
      exact hinter_ne1 hr1R hr4R (by rw [hinter14]; simp)

end ProofGen.Conjecture199.Kappa3Tree4NoTight
