import ProofGen.Conjecture199.Conjecture199BJCompLemma13No2r1

/-!
# WOWII Conjecture 199 — Forced Cross-Edge in `L = 2r + 2` (Module #117)

In the short-segment regime (`∀ a b, IsNextAtt a b → fdist a b ≤ 3`) with
`r = |AttSet| ≥ 2` and `L = 2 * r + 2`, Module #113 gives `|B ∩ C| = r - 2`,
so `|B \ C| = |C \ B| = 2`.

Every vertex of `B ∩ C` is isolated in `G - Vatt` (just as in Module #116),
and `H` is a separate component in `G - Vatt`.  By `1`-toughness (`NotInK G`),
`G - Vatt` has at most `r` components, so the remaining `4` vertices
`(B \ C) ∪ (C \ B)` (two length-2 segments `{u_1, w_1}` and `{u_2, w_2}`) must
lie in a **single** connected component of `G - Vatt`!

In particular, there **must** exist a cross-edge between `cyc '' (B \ C)` and
`cyc '' (C \ B)` connecting the two distinct length-2 segments (since `B \ C`
is independent by `comp_U_indep` and `C \ B` is independent by `comp_W_indep`).

For `r = 3`, this proves that in the **only** non-`L=9` surviving case
`L = 8` (`lemma13_r3_len8_or_len9`), the two length-2 segments must be joined
by a cross-edge `u_i ~ w_j` (`i ≠ j`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13Len2r2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Forced cross-edge in `L = 2r + 2` (Module #117):**
In the short-segment regime with `|AttSet| = r ≥ 2`, `L = 2r + 2`, single
off-cycle component `H`, and `1`-toughness (`NotInK G`), for any two distinct
vertices `u1, u2 ∈ B \ C`, there is a cross-edge joining one of `{u1, u2}` to
a vertex `w ∈ C \ B` whose adjacent predecessor/successor is distinct (i.e.,
`G - Vatt` cannot split `{u1, u2} ∪ (C \ B)` into two components). -/
theorem short_len_2r_add_2_same_comp {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {u1 u2 : Fin L}
    (hu1 : u1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : u2 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hne : u1 ≠ u2) :
    ∃ (p : {x : V // x ∈ (Vatt G cyc H : Set V)ᶜ})
      (q : {x : V // x ∈ (Vatt G cyc H : Set V)ᶜ}),
      p.val = cyc u1 ∧ q.val = cyc u2 ∧
      (G.induce ((Vatt G cyc H : Set V)ᶜ)).Reachable p q := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  let Vset := Vatt G cyc H
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hCcard : C.card = A.card := Finset.card_image_of_injective A
    ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
  have hVcard : Vset.card = A.card := card_Vatt_eq_AttSet hcyc
  have hVne : Vset.Nonempty := by
    obtain ⟨a, ha⟩ := hAtt
    exact ⟨cyc a, mem_Vatt.mpr ⟨a, mem_AttSet.mp ha, rfl⟩⟩
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ C).card = 3 * A.card at hid
  change L = 2 * A.card + 2 at hL2r2
  have hIcard : (B ∩ C).card = A.card - 2 := by omega
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  have hcover : A ∪ B ∪ C = (Finset.univ : Finset (Fin L)) := by
    apply Finset.eq_univ_iff_forall.mpr
    intro k
    rcases cycle_vertex_classify hmax (by omega) hAtt k with
      hk | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_AttSet.mpr hk))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_a)))
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b))
    · have h4 := hkin.1; have h3 := hshort c c' hnext; omega
  have hmemU : ∀ k ∈ B, cyc k ∈ USucc G cyc H := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact mem_USucc.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  have hmemW : ∀ k ∈ C, cyc k ∈ WPred G cyc H := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact mem_WPred.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  have hnotV_of_B : ∀ k ∈ B, cyc k ∉ Vset := by
    intro k hk hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨t, ht, hEq⟩ := mem_Vatt.mp hm
    exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hj) (hcyc hEq ▸ ht)
  have hBC_iso : ∀ s ∈ B ∩ C, ∀ y : V, G.Adj (cyc s) y → y ∈ Vset := by
    intro s hs y hsy
    have hsB : s ∈ B := (Finset.mem_inter.mp hs).1
    have hsC : s ∈ C := (Finset.mem_inter.mp hs).2
    by_cases hyH : y ∈ H
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hsB
      exact absurd (false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hj) ⟨y, hyH, hsy⟩) id
    · obtain ⟨t, rfl⟩ := hsingle y hyH
      have ht_mem : t ∈ A ∪ B ∪ C := by rw [hcover]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp ht_mem with htAB | htC
      · rcases Finset.mem_union.mp htAB with htA | htB
        · exact mem_Vatt.mpr ⟨t, mem_AttSet.mp htA, rfl⟩
        · exact (hU_indep (hmemU s hsB) (hmemU t htB) (G.ne_of_adj hsy) hsy).elim
      · exact (hW_indep (hmemW s hsC) (hmemW t htC) (G.ne_of_adj hsy) hsy).elim
  have hiso_eq : ∀ {s : Fin L}, s ∈ B ∩ C →
      ∀ {p q : {x : V // x ∈ (Vset : Set V)ᶜ}},
      (G.induce ((Vset : Set V)ᶜ)).Walk p q → p.val = cyc s → q.val = cyc s := by
    intro s hs p q w hp
    cases w with
    | nil => exact hp
    | @cons _ z _ hadj _ =>
      exact absurd (hBC_iso s hs z.val (hp ▸ hadj)) z.property
  have hreach_H_only : ∀ {p q : {x : V // x ∈ (Vset : Set V)ᶜ}},
      (G.induce ((Vset : Set V)ᶜ)).Walk p q → p.val ∈ H → q.val ∈ H := by
    intro p q w hp
    induction w with
    | nil => exact hp
    | @cons x y z hadj _ ih =>
      apply ih
      by_contra hyH
      obtain ⟨t, ht⟩ := hsingle y.val hyH
      have hx_adj : G.Adj x.val (cyc t) := by rw [ht]; exact hadj
      have ht_mem : t ∈ A ∪ B ∪ C := by rw [hcover]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp ht_mem with htAB | htC
      · rcases Finset.mem_union.mp htAB with htA | htB
        · exact y.property (by rw [← ht]; exact mem_Vatt.mpr ⟨t, mem_AttSet.mp htA, rfl⟩)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp htB
          exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hj) ⟨x.val, hp, hx_adj.symm⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp htC
        have hpred : AttIdx G cyc H (cPred j) := ⟨x.val, hp, hx_adj.symm⟩
        exact false_of_att_consec hmax hconn hdisj hpred
          (by rw [cSucc_cPred]; exact mem_AttSet.mp hj)
  have hu1_notV : cyc u1 ∉ Vset := hnotV_of_B u1 (Finset.mem_sdiff.mp hu1).1
  have hu2_notV : cyc u2 ∉ Vset := hnotV_of_B u2 (Finset.mem_sdiff.mp hu2).1
  refine ⟨⟨cyc u1, hu1_notV⟩, ⟨cyc u2, hu2_notV⟩, rfl, rfl, ?_⟩
  by_contra hnot_reach
  obtain ⟨h0, hh0⟩ := hHne
  let S : Finset V := insert h0 (insert (cyc u1) (insert (cyc u2) ((B ∩ C).image cyc)))
  have hh0_notV : h0 ∉ Vset := not_mem_Vatt_of_mem_H hdisj hh0
  have hS_notV : ∀ x ∈ S, x ∉ Vset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hh0_notV
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hu1_notV
      · rcases Finset.mem_insert.mp hx2 with rfl | hx3
        · exact hu2_notV
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx3
          exact hnotV_of_B s (Finset.mem_inter.mp hs).1
  have hScard : S.card = A.card + 1 := by
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_image]
          rintro (he | he | ⟨s, _, hs⟩)
          · exact hdisj h0 hh0 u1 he
          · exact hdisj h0 hh0 u2 he
          · exact hdisj h0 hh0 s hs.symm),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_image]
          rintro (he | ⟨s, hs, hEq⟩)
          · exact hne (hcyc he)
          · exact (Finset.mem_sdiff.mp hu1).2 ((hcyc hEq) ▸ (Finset.mem_inter.mp hs).2)),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_image]
          rintro ⟨s, hs, hEq⟩
          exact (Finset.mem_sdiff.mp hu2).2 ((hcyc hEq) ▸ (Finset.mem_inter.mp hs).2)),
        Finset.card_image_of_injective _ hcyc, hIcard]
    omega
  let f : {x : V // x ∈ S} → (G.induce ((Vset : Set V)ᶜ)).ConnectedComponent :=
    fun ⟨x, hx⟩ => (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk ⟨x, hS_notV x hx⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    change (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ =
      (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ at hxy
    rw [SimpleGraph.ConnectedComponent.eq] at hxy
    obtain ⟨w⟩ := hxy
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · have hyH : y ∈ H := hreach_H_only w hh0
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · rfl
      · rcases Finset.mem_insert.mp hy1 with heq | hy2
        · exact absurd (heq ▸ hyH) (fun h => hdisj (cyc u1) h u1 rfl)
        · rcases Finset.mem_insert.mp hy2 with heq | hy3
          · exact absurd (heq ▸ hyH) (fun h => hdisj (cyc u2) h u2 rfl)
          · obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hy3
            exact absurd (heq ▸ hyH) (fun h => hdisj (cyc s) h s rfl)
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact absurd (hreach_H_only w.reverse hh0) (hdisj (cyc u1) · u1 rfl)
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · rfl
          · rcases Finset.mem_insert.mp hy2 with heq | hy3
            · subst heq; exact absurd ⟨w⟩ hnot_reach
            · obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hy3
              have := hiso_eq hs w.reverse heq.symm
              exact absurd (hcyc this.symm) (fun hEq =>
                (Finset.mem_sdiff.mp hu1).2 (hEq ▸ (Finset.mem_inter.mp hs).2))
      · rcases Finset.mem_insert.mp hx2 with rfl | hx3
        · rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact absurd (hreach_H_only w.reverse hh0) (hdisj (cyc u2) · u2 rfl)
          · rcases Finset.mem_insert.mp hy1 with heq | hy2
            · exact absurd ⟨heq ▸ w.reverse⟩ hnot_reach
            · rcases Finset.mem_insert.mp hy2 with rfl | hy3
              · rfl
              · obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hy3
                have := hiso_eq hs w.reverse heq.symm
                exact absurd (hcyc this.symm) (fun hEq =>
                  (Finset.mem_sdiff.mp hu2).2 (hEq ▸ (Finset.mem_inter.mp hs).2))
        · obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hx3
          exact heq.symm.trans (hiso_eq hs w heq.symm).symm
  have hle_comp := Nat.card_le_card_of_injective f hf_inj
  have hdom_card : Nat.card {x : V // x ∈ S} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hdom_card, hScard] at hle_comp
  have ht := htough Vset hVne
  omega

end ProofGen.Conjecture199.BJCompLemma13Len2r2
