import ProofGen.Conjecture199.Conjecture199BJCompLemma13R3Cases

/-!
# WOWII Conjecture 199 — Eliminating `L = 2r + 1` in Lemma 13 (Module #116)

In the short-segment regime (`∀ a b, IsNextAtt a b → fdist a b ≤ 3`) with
`r = |AttSet| ≥ 2` and `L = 2 * r + 1`, Module #113 gives `|B ∩ C| = r - 1`
(where `B = A.image cSucc` and `C = A.image cPred`).

Every vertex `s ∈ B ∩ C` lies in **both** `USucc` and `WPred`, hence is
non-adjacent to:
- every other vertex of `USucc` (`comp_U_indep`),
- every other vertex of `WPred` (`comp_W_indep`),
- every vertex of `H` (`false_of_att_consec`).

And `B \ C` has size `1` (say `{u_1}`), non-adjacent to `H` and to all of
`B ∩ C`.  Thus, when every off-cycle vertex lies in `H`, deleting `Vatt`
(size `r`) isolates all `r - 1` vertices of `B ∩ C`, separates `u_1` from
`H ∪ (B ∩ C)`, and leaves `H` — giving at least `(r - 1) + 1 + 1 = r + 1 > r`
connected components in `G - Vatt`, **directly contradicting `NotInK G`!**

Corollary for `r = 3`: **both `L = 6` and `L = 7` are eliminated**, leaving
only **`L = 8` (`|B ∩ C| = 1`) or `L = 9` (`|B ∩ C| = 0`, all segments length 2)**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13No2r1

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
open ProofGen.Conjecture199.BJCompLemma13R3Cases
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General `L = 2r + 1` elimination (Module #116):**
In the short-segment regime with `|AttSet| = r ≥ 2`, `L = 2r + 1`, single
off-cycle component `H`, and `1`-toughness (`NotInK G`), `G - Vatt` has at
least `r + 1` connected components (`r - 1` isolated vertices in `B ∩ C`, plus
the component of `u_1 ∈ B \ C`, plus `H`), contradicting `NotInK G`. -/
theorem short_len_2r_add_1_not_notInK_of_single_comp {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hL2r1 : L = 2 * (AttSet G cyc H).card + 1)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G) : False := by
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
  change L = 2 * A.card + 1 at hL2r1
  have hIcard : (B ∩ C).card = A.card - 1 := by omega
  have hsdiff_card : (B \ C).card = 1 := by
    have := Finset.card_sdiff_add_card_inter B C
    omega
  obtain ⟨uIdx, hu_mem⟩ := Finset.card_pos.mp (by omega : 0 < (B \ C).card)
  have huB : uIdx ∈ B := (Finset.mem_sdiff.mp hu_mem).1
  have hu_notC : uIdx ∉ C := (Finset.mem_sdiff.mp hu_mem).2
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
  -- Every `s ∈ B ∩ C` is completely isolated in `G - Vset`.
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
  -- Every neighbor of `cyc uIdx` outside `Vset ∪ {cyc s | s ∈ B ∩ C}` lies in `cyc '' (C \ B)`
  -- (in particular, `cyc uIdx` has no neighbor in `H`!).
  have hu_not_adj_H : ∀ y ∈ H, ¬ G.Adj (cyc uIdx) y := by
    intro y hyH huy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huB
    exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hj) ⟨y, hyH, huy⟩
  -- Build an injection from `insert h0 (insert (cyc uIdx) ((B ∩ C).image cyc))`
  -- of size `1 + 1 + (r - 1) = r + 1` into `(G - Vset).ConnectedComponent`.
  obtain ⟨h0, hh0⟩ := hHne
  let S : Finset V := insert h0 (insert (cyc uIdx) ((B ∩ C).image cyc))
  have hh0_notV : h0 ∉ Vset := not_mem_Vatt_of_mem_H hdisj hh0
  have hu_notV : cyc uIdx ∉ Vset := hnotV_of_B uIdx huB
  have hS_notV : ∀ x ∈ S, x ∉ Vset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hh0_notV
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hu_notV
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx2
        exact hnotV_of_B s (Finset.mem_inter.mp hs).1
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
  have hh0_not_img : h0 ∉ (B ∩ C).image cyc := by
    intro hm
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
    exact hdisj h0 hh0 s hs.symm
  have hu_not_img : cyc uIdx ∉ (B ∩ C).image cyc := by
    intro hm
    obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp hm
    have := hcyc hEq
    subst this
    exact hu_notC (Finset.mem_inter.mp hs).2
  have hh0_ne_u : h0 ≠ cyc uIdx := hdisj h0 hh0 uIdx
  have hScard : S.card = A.card + 1 := by
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert]
          rintro (he | hm)
          · exact hh0_ne_u he
          · exact hh0_not_img hm),
        Finset.card_insert_of_notMem hu_not_img,
        Finset.card_image_of_injective _ hcyc, hIcard]
    omega
  have hiso_eq : ∀ {s : Fin L}, s ∈ B ∩ C →
      ∀ {p q : {x : V // x ∈ (Vset : Set V)ᶜ}},
      (G.induce ((Vset : Set V)ᶜ)).Walk p q → p.val = cyc s → q.val = cyc s := by
    intro s hs p q w hp
    cases w with
    | nil => exact hp
    | @cons _ z _ hadj _ =>
      exact absurd (hBC_iso s hs z.val (hp ▸ hadj)) z.property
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
        · exact absurd (heq ▸ hyH) (fun h => hdisj (cyc uIdx) h uIdx rfl)
        · obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hy2
          exact absurd (heq ▸ hyH) (fun h => hdisj (cyc s) h s rfl)
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact absurd (hreach_H_only w.reverse hh0) (hdisj (cyc uIdx) · uIdx rfl)
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · rfl
          · obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hy2
            have := hiso_eq hs w.reverse heq.symm
            exact absurd (hcyc this.symm) (by intro hEq; exact hu_notC (hEq ▸ (Finset.mem_inter.mp hs).2))
      · obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hx2
        exact heq.symm.trans (hiso_eq hs w heq.symm).symm
  have hle_comp := Nat.card_le_card_of_injective f hf_inj
  have hdom_card : Nat.card {x : V // x ∈ S} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hdom_card, hScard] at hle_comp
  have ht := htough Vset hVne
  omega

/-- **Sharpened Lemma 13 `r = 3` classification (eliminates both `L = 6` and `L = 7`!):**
Only `L = 8` (`|B ∩ C| = 1`) or `L = 9` (`|B ∩ C| = 0`, all length-2) remain. -/
theorem lemma13_r3_len8_or_len9 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G) :
    (L = 8 ∧
      (((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L))).card = 1) ∨
    (L = 9 ∧
      (((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L))).card = 0 ∧
      (∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b = 3)) := by
  rcases lemma13_r3_classification hmax hconn hdisj hHne hr hshort hsingle htough with
    ⟨h7, _⟩ | h8 | h9
  · exact (short_len_2r_add_1_not_notInK_of_single_comp hmax hconn hdisj hHne
      (by omega) hshort (by omega) hsingle htough).elim
  · exact Or.inl h8
  · exact Or.inr h9

end ProofGen.Conjecture199.BJCompLemma13No2r1
