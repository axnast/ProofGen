import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2SharedR3Close

/-!
# WOWII Conjecture 199 — Zero-`hsingle` `r = 3`, `L = 8` Closure from `κ = 3` & `r = 3, L = 9` Off-Cycle Arc (Module #187)

1. **`exists_two_nbrs_ne_of_kappa_ge_three`**:
   In any connected graph with `κ(G) = 3` and `|V| ≥ 4`, every vertex `v ≠ z`
   has at least two distinct neighbors `y1 ≠ y2` both distinct from `z`.
2. **`cone_L2r2_shared_i0_r3_false_of_kappa`**:
   Eliminates the explicit `hdeg` hypothesis from Module #186
   (`cone_L2r2_shared_i0_r3_false_multi`) using `hG : G.Connected` and
   `hκ : vertexConnectivity G = 3`.
3. **`r3_len9_off_nbr_forces_other_U_arc`**:
   Reuses `false_of_insert_adj_cSucc` (Module #186) in **`r = 3, L = 9`**
   (all 3 segments of length 2, arbitrary off-cycle components, zero `hsingle`!):
   if `w_a = cPred b` has an off-cycle neighbor `y ∈ G - (C ∪ H)` and `α ≤ 4`,
   then `y` MUST be adjacent to `cSucc b` or `cSucc c` (giving an arc
   `w_a → u_b` or `w_a → u_c`!).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Final

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Close
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `G` is connected with `κ(G) = 3` and has a vertex outside `{v, z, w}`,
then `v` has at least two distinct neighbors other than `z`. -/
theorem exists_two_nbrs_ne_of_kappa_ge_three {G : SimpleGraph V}
    (hG : G.Connected) (hκ : vertexConnectivity G = 3)
    (hcard4 : 4 ≤ Fintype.card V)
    {v z : V} (hvz : v ≠ z)
    (hextra : ∃ x : V, x ≠ v ∧ x ≠ z) :
    ∃ y1 y2 : V, y1 ≠ y2 ∧ y1 ≠ z ∧ y2 ≠ z ∧ G.Adj v y1 ∧ G.Adj v y2 := by
  classical
  have hsep : SepGe G 3 := sepGe_of_vertexConnectivity hG hκ
  -- Step 1: find `y1 ≠ z` adjacent to `v` via connectedness of `G - {z}`
  have hc1 : (G.induce (({z} : Finset V) : Set V)ᶜ).Connected :=
    hsep {z} (by simp)
  obtain ⟨x0, hx0v, hx0z⟩ := hextra
  have hv_mem : v ∈ (({z} : Finset V) : Set V)ᶜ := by simp [hvz]
  have hx_mem : x0 ∈ (({z} : Finset V) : Set V)ᶜ := by simp [hx0z]
  obtain ⟨p1⟩ := hc1.preconnected ⟨v, hv_mem⟩ ⟨x0, hx_mem⟩
  have ⟨y1, hy1z, hvy1⟩ : ∃ y1 : V, y1 ≠ z ∧ G.Adj v y1 := by
    cases p1 with
    | nil => exact absurd rfl hx0v.symm
    | cons hadj _ =>
      rename_i w _
      exact ⟨w.val, by simpa using w.property, hadj⟩
  -- Step 2: find `y2 ≠ y1, y2 ≠ z` adjacent to `v` via connectedness of `G - {z, y1}`
  have hc2 : (G.induce (({z, y1} : Finset V) : Set V)ᶜ).Connected :=
    hsep {z, y1} (by
      rw [Finset.card_pair hy1z.symm]; omega)
  have hv_mem2 : v ∈ (({z, y1} : Finset V) : Set V)ᶜ := by
    simp [hvz, G.ne_of_adj hvy1]
  have ⟨x2, hx2_not⟩ : ∃ x2 : V, x2 ∉ ({v, z, y1} : Finset V) := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ ({v, z, y1} : Finset V) := fun w _ => hall w
    have hle := Finset.card_le_card hsub
    have hle3 : ({v, z, y1} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le v {z, y1}).trans (by
        have := Finset.card_insert_le z {y1}; simp at this; omega)
    rw [Finset.card_univ] at hle
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx2_not
  have hx2_mem : x2 ∈ (({z, y1} : Finset V) : Set V)ᶜ := by
    simp [hx2_not.2.1, hx2_not.2.2]
  obtain ⟨p2⟩ := hc2.preconnected ⟨v, hv_mem2⟩ ⟨x2, hx2_mem⟩
  cases p2 with
  | nil => exact absurd rfl hx2_not.1
  | cons hadj _ =>
    rename_i w _
    have hw_not : w.val ≠ z ∧ w.val ≠ y1 := by
      have := w.property
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, not_or] at this
      exact this
    exact ⟨y1, w.val, hw_not.2.symm, hy1z, hw_not.1, hvy1, hadj⟩

/-- **Unconditional zero-`hsingle` `r = 3, L = 8` shared-`i0` closure from `κ(G) = 3` (Module #187).** -/
theorem cone_L2r2_shared_i0_r3_false_of_kappa {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 i0 b2 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2) :
    False := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hpos_w1 : pos a1 (cPred i0) = 2 := by
    have hne : a1 ≠ i0 := fun h => by rw [← h, pos_self] at hp_i0; omega
    have := pos_cPred_of_ne (base := a1) (a := i0) hne
    change pos a1 (cPred i0) = 2; omega
  have hw1_ne_i0 : cyc (cPred i0) ≠ cyc i0 := fun h => by
    have hp := congrArg (pos a1) (hcyc h); omega
  obtain ⟨h0, hh0⟩ := hHne
  have hcard4 : 4 ≤ Fintype.card V := by
    have hle : L ≤ Fintype.card V := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cyc hcyc
    omega
  have hdeg := exists_two_nbrs_ne_of_kappa_ge_three hG hκ hcard4 hw1_ne_i0
    ⟨h0, hdisj h0 hh0 (cPred i0), hdisj h0 hh0 i0⟩
  exact cone_L2r2_shared_i0_r3_false_multi hmax hconn hdisj hHno ⟨h0, hh0⟩
    hr halpha hshort hL8 htough huniv ha1_att hi0_att hb2_att hp_i0 hp_b2
    hu1 hu2 hu_ne hw1 hw2 hw_ne hdeg

/-- **`r = 3, L = 9` (all length-2) off-cycle neighbor of `w_a = cPred b` must
attach to `u_b = cSucc b` or `u_c = cSucc c` (Module #187):**
If it attached to `u_a = cSucc a`, `false_of_insert_adj_cSucc` gives `False`
immediately; otherwise `{h0, y, u_a, u_b, u_c}` contradicts `AlphaLe G 4`. -/
theorem r3_len9_off_nbr_forces_other_U_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hL9 : L = 9)
    {a b c : Fin L}
    (ha_att : AttIdx G cyc H a)
    (hb_att : AttIdx G cyc H b)
    (hc_att : AttIdx G cyc H c)
    (hp_b : pos a b = 3)
    (hp_c : pos a c = 6)
    {y : V}
    (hyC : ¬ Cmem cyc y) (hyH : y ∉ H)
    (hadj : G.Adj (cyc (cPred b)) y) :
    G.Adj y (cyc (cSucc b)) ∨ G.Adj y (cyc (cSucc c)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hAtt3 : AttSet G cyc H = {a, b, c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_AttSet.mpr ha_att
      · exact mem_AttSet.mpr hb_att
      · exact mem_AttSet.mpr hc_att
    · have h12 : a ≠ b := fun h => by rw [h, pos_self] at hp_b; omega
      have h13 : a ≠ c := fun h => by rw [h, pos_self] at hp_c; omega
      have h23 : b ≠ c := fun h => by rw [h, hp_c] at hp_b; omega
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [h23]
      · simp [h12, h13]
  have hsucc_lt : ∀ x : Fin L, pos a x + 1 < L → pos a (cSucc x) = pos a x + 1 := by
    intro x hlt
    apply pos_cSucc_of_ne
    intro he
    have hp0 := congrArg (pos a) (congrArg cPred he)
    rw [cPred_cSucc] at hp0
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a
    omega
  have hp_ua : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hp_ub : pos a (cSucc b) = 4 := by have := hsucc_lt b (by omega); omega
  have hp_uc : pos a (cSucc c) = 7 := by have := hsucc_lt c (by omega); omega
  have hp_wb : pos a (cPred b) = 2 := by
    have hne : a ≠ b := fun h => by rw [← h, pos_self] at hp_b; omega
    have := pos_cPred_of_ne (base := a) (a := b) hne
    change pos a (cPred b) = 2; omega
  have hcu : cSucc (cSucc a) = cPred b := by
    apply pos_injective a
    have := hsucc_lt (cSucc a) (by omega); omega
  have hno_y_ua : ¬ G.Adj y (cyc (cSucc a)) := fun hyua =>
    false_of_insert_adj_cSucc hmax hyC hyua.symm (hcu ▸ hadj.symm)
  by_contra hnone
  push Not at hnone
  obtain ⟨h0, hh0⟩ := hHne
  have hnot_att : ∀ t : Fin L, pos a t = 1 ∨ pos a t = 4 ∨ pos a t = 7 →
      t ∉ AttSet G cyc H := by
    intro t ht hm
    rw [hAtt3] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> (try rw [pos_self] at ht) <;> omega
  have hno_h0_cyc : ∀ t : Fin L, t ∉ AttSet G cyc H → ¬ G.Adj h0 (cyc t) :=
    fun t ht h => ht (mem_AttSet.mpr ⟨h0, hh0, h.symm⟩)
  have hno_h0_y : ¬ G.Adj h0 y := fun h => by
    obtain ⟨k, hk⟩ := hHno h0 hh0 y hyH h; exact hyC ⟨k, hk⟩
  have hno_U : ∀ x y' : Fin L, x ≠ y' → AttIdx G cyc H x → AttIdx G cyc H y' →
      ¬ G.Adj (cyc (cSucc x)) (cyc (cSucc y')) := fun x y' hne hx hy' h =>
    no_arc_USucc_distinct hmax hconn hdisj hne hx hy' (Arc.of_adj h)
  let I : Finset V := {h0, y, cyc (cSucc a), cyc (cSucc b), cyc (cSucc c)}
  have hcard : I.card = 5 := by
    have hne_cyc : ∀ x y' : Fin L, pos a x ≠ pos a y' → cyc x ≠ cyc y' :=
      fun _ _ hxy he => hxy (congrArg (pos a) (hcyc he))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_cyc (cSucc b) (cSucc c) (by omega)]
    · simp [hne_cyc (cSucc a) (cSucc b) (by omega), hne_cyc (cSucc a) (cSucc c) (by omega)]
    · simp [show y ≠ cyc (cSucc a) from fun h => hyC ⟨cSucc a, h.symm⟩,
            show y ≠ cyc (cSucc b) from fun h => hyC ⟨cSucc b, h.symm⟩,
            show y ≠ cyc (cSucc c) from fun h => hyC ⟨cSucc c, h.symm⟩]
    · simp [show h0 ≠ y from fun h => hyH (h ▸ hh0),
            hdisj h0 hh0 (cSucc a), hdisj h0 hh0 (cSucc b), hdisj h0 hh0 (cSucc c)]
  have hInd : G.IsIndepSet (I : Set V) := by
    intro x hx z hz hxz h
    simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals try exact hxz rfl
    all_goals try exact hno_h0_y h
    all_goals try exact hno_h0_y h.symm
    all_goals try exact hno_h0_cyc _ (hnot_att _ (by omega)) h
    all_goals try exact hno_h0_cyc _ (hnot_att _ (by omega)) h.symm
    all_goals try exact hno_y_ua h
    all_goals try exact hno_y_ua h.symm
    all_goals try exact hnone.1 h
    all_goals try exact hnone.1 h.symm
    all_goals try exact hnone.2 h
    all_goals try exact hnone.2 h.symm
    all_goals try exact hno_U _ _ (fun he => by rw [he, pos_self] at hp_b; omega) ha_att hb_att h
    all_goals try exact hno_U _ _ (fun he => by rw [he, pos_self] at hp_b; omega) hb_att ha_att h
    all_goals try exact hno_U _ _ (fun he => by rw [he, pos_self] at hp_c; omega) ha_att hc_att h
    all_goals try exact hno_U _ _ (fun he => by rw [he, pos_self] at hp_c; omega) hc_att ha_att h
    all_goals try exact hno_U _ _ (fun he => by rw [he, hp_c] at hp_b; omega) hb_att hc_att h
    all_goals try exact hno_U _ _ (fun he => by rw [he, hp_b] at hp_c; omega) hc_att hb_att h
  have hle := halpha I hInd
  omega

end ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Final
