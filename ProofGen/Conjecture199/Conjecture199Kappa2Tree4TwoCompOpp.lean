import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoComp
import ProofGen.Conjecture199.Conjecture199ChvatalErdos

/-!
# WOWII Conjecture 199 — A.1: Unconditional Closure of Opposite-Domination 2-Cuts (Module #266)

In ANY `2`-connected graph `G` with `TreeLe G 4` and ANY `2`-cut `S = {s1, s2}`
decomposing `G - S` into `2` disjoint connected closed components `C1, C2` such that
**`s1` dominates ALL of `C1` and `s2` dominates ALL of `C2`**:

1. By **Module #265** (`two_cut_two_comps_no_indep3_of_dom`), both `G[C1]` and `G[C2]`
   have independence number `≤ 2`.
2. By **Chvátal–Erdős** (`hamPath_of_alpha_le_kappa_add_one`), since both `G[C1]` and
   `G[C2]` are connected (`κ ≥ 1` for `|Cᵢ| ≥ 2`, `Walk.nil` for `|Cᵢ| = 1`) with
   `α ≤ 2 ≤ κ + 1`, they admit Hamiltonian paths `p1 = (v₁, ..., v_k)` and
   `p2 = (w₁, ..., w_m)`.
3. By **Module #254** (`two_cut_vertex_has_nbr_in_comp`), `s2` has a neighbor `v_j ∈ C1`.
   - If `j = 1`: **`s1 — v_k — ... — v₁ — s2 — w₁ — ... — w_m`**.
   - If `j > 1`: **`v₁ — ... — v_{j-1} — s1 — v_k — ... — v_j — s2 — w₁ — ... — w_m`**.

Every single vertex is visited exactly once — **100% unconditional Hamiltonian path!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompOpp

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Sep
open ProofGen.Conjecture199.Kappa2Tree4TwoComp

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma one_le_vertexConnectivity_of_connected {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hH : H.Connected) (hcard2 : 2 ≤ Fintype.card W) :
    1 ≤ vertexConnectivity H := by
  classical
  have hmem : ∀ k : ℕ, k = 0 →
      ¬ ∃ S : Finset W, S.card = k ∧
        (¬ (H.induce ((S : Set W)ᶜ)).Connected ∨ S.card = Fintype.card W - 1) := by
    rintro _ rfl ⟨S, hSc, hnd | hcard_eq⟩
    · have hSe : S = ∅ := Finset.card_eq_zero.mp hSc; subst hSe
      apply hnd
      have hne_c : Nonempty ↥(((∅ : Finset W) : Set W)ᶜ) := ⟨⟨hH.nonempty.some, by simp⟩⟩
      exact { preconnected := fun a b => by
                obtain ⟨p⟩ := hH.preconnected a.val b.val
                exact ⟨p.induce (((∅ : Finset W) : Set W)ᶜ) (fun _ _ => by simp)⟩
              nonempty := hne_c }
    · omega
  have hne : {k : ℕ | ∃ S : Finset W, S.card = k ∧
      (¬ (H.induce ((S : Set W)ᶜ)).Connected ∨ S.card = Fintype.card W - 1)}.Nonempty := by
    obtain ⟨w⟩ := hH.nonempty
    exact ⟨Fintype.card W - 1, Finset.univ.erase w,
      by rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ],
      Or.inr (by rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ])⟩
  have hdef : vertexConnectivity H = sInf {k : ℕ | ∃ S : Finset W, S.card = k ∧
      (¬ (H.induce ((S : Set W)ᶜ)).Connected ∨ S.card = Fintype.card W - 1)} := by
    unfold vertexConnectivity; exact ite_eq_left hH
  rw [hdef]
  have hmin := Nat.sInf_mem hne
  by_contra hlt
  have h0 : sInf {k : ℕ | ∃ S : Finset W, S.card = k ∧
      (¬ (H.induce ((S : Set W)ᶜ)).Connected ∨ S.card = Fintype.card W - 1)} = 0 := by omega
  rw [h0] at hmin
  exact hmem 0 rfl hmin

private lemma hamPath_of_connected_alpha_le_two {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hH : H.Connected) (hα2 : H.indepNum ≤ 2) :
    ∃ a b : W, ∃ p : H.Walk a b, p.IsHamiltonian := by
  by_cases h1 : Fintype.card W ≤ 1
  · obtain ⟨w⟩ := hH.nonempty
    refine ⟨w, w, Walk.nil, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    have hge1 : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hH.nonempty
    exact ⟨Walk.IsPath.nil, by simp; omega⟩
  · have hκ1 := one_le_vertexConnectivity_of_connected hH (by omega)
    exact hamPath_of_alpha_le_kappa_add_one H hH (by omega)

/-- **Unconditional Closure of Opposite-Domination 2-Cuts (Module #266):**
If `{s1, s2}` is a `2`-cut with `2` disjoint connected closed components `C1, C2`
under `TreeLe G 4`, `s1` dominates ALL of `C1`, and `s2` dominates ALL of `C2`,
then `G` has an **explicit Hamiltonian path**! -/
theorem hamPath_of_two_cut_two_comps_opp_dom {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {s1 s2 : V} (hs12 : s1 ≠ s2)
    {C1 C2 : Finset V}
    (hC1ne : C1.Nonempty) (hC2ne : C2.Nonempty)
    (hs1C1 : s1 ∉ C1) (hs2C1 : s2 ∉ C1)
    (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (h12 : Disjoint C1 C2)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hclosed2 : ∀ x ∈ C2, ∀ y : V, y ∉ C2 → G.Adj x y → y = s1 ∨ y = s2)
    (hconn1 : (G.induce (C1 : Set V)).Connected)
    (hconn2 : (G.induce (C2 : Set V)).Connected)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x)
    (hdom2 : ∀ x ∈ C2, G.Adj s2 x)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ C2) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have ho1_ex := hC2ne; obtain ⟨o1, ho1⟩ := ho1_ex
  have ho2_ex := hC1ne; obtain ⟨o2, ho2⟩ := ho2_ex
  obtain ⟨c2, hc2, hs1c2⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12 hC2ne hs1C2 hs2C2 hclosed2
    ⟨o2, Finset.disjoint_left.mp h12 ho2, fun h => hs1C1 (h ▸ ho2), fun h => hs2C1 (h ▸ ho2)⟩
  obtain ⟨c1, hc1, hs2c1⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12.symm hC1ne hs2C1 hs1C1
    (fun x hx y hy ha => (hclosed1 x hx y hy ha).symm)
    ⟨o1, Finset.disjoint_left.mp h12.symm ho1, fun h => hs2C2 (h ▸ ho1), fun h => hs1C2 (h ▸ ho1)⟩
  -- Both `G[C1]` and `G[C2]` have `indepNum ≤ 2` by #265!
  have hα_le : ∀ (s s' : V) (A B : Finset V) (_ : s ∉ A) (_ : s ∉ B) (_ : s' ∉ B)
      (_ : Disjoint A B) (_ : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y → y = s ∨ y = s')
      (_ : ∀ x ∈ A, G.Adj s x) {b : V} (_ : b ∈ B) (_ : G.Adj s b),
      (G.induce (A : Set V)).indepNum ≤ 2 := fun s s' A B hsA hsB hs'B hAB hcl hdom _ hb hsb => by
    by_contra hgt
    obtain ⟨I, hI⟩ := (G.induce (A : Set V)).exists_isNIndepSet_indepNum
    have h3 : 3 ≤ I.card := by rw [hI.2]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (I.erase a).card)
    have hcb_pos : 0 < ((I.erase a).erase b1).card := by
      rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem ha]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hcb_pos
    have hb1I := Finset.mem_of_mem_erase hb1
    have hcI := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    have hba : b1 ≠ a := Finset.ne_of_mem_erase hb1
    have hcb : c ≠ b1 := Finset.ne_of_mem_erase hc
    have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
    exact two_cut_two_comps_no_indep3_of_dom htree hsA hsB hs'B hAB hcl hdom
      hb hsb a.property b1.property c.property
      (fun h => hba (Subtype.ext h.symm)) (fun h => hca (Subtype.ext h.symm)) (fun h => hcb (Subtype.ext h.symm))
      (hI.1 ha hb1I (fun h => hba h.symm)) (hI.1 ha hcI (fun h => hca h.symm)) (hI.1 hb1I hcI (fun h => hcb h.symm))
  have hα1 : (G.induce (C1 : Set V)).indepNum ≤ 2 :=
    hα_le s1 s2 C1 C2 hs1C1 hs1C2 hs2C2 h12 hclosed1 hdom1 hc2 hs1c2
  have hα2 : (G.induce (C2 : Set V)).indepNum ≤ 2 :=
    hα_le s2 s1 C2 C1 hs2C2 hs2C1 hs1C1 h12.symm (fun x hx y hy ha' => (hclosed2 x hx y hy ha').symm) hdom2 hc1 hs2c1
  obtain ⟨u1, v1, p1_sub, hp1_ham⟩ := hamPath_of_connected_alpha_le_two hconn1 hα1
  obtain ⟨u2, v2, p2_sub, hp2_ham⟩ := hamPath_of_connected_alpha_le_two hconn2 hα2
  have hC1_pos : 1 ≤ C1.card := Finset.card_pos.mpr hC1ne
  have hC2_pos : 1 ≤ C2.card := Finset.card_pos.mpr hC2ne
  have hlen_p1 : p1_sub.length + 1 = C1.card := by
    have h := hp1_ham.length_eq
    have hc : Fintype.card ↥(C1 : Set V) = C1.card := Fintype.card_coe C1
    omega
  have hlen_p2 : p2_sub.length + 1 = C2.card := by
    have h := hp2_ham.length_eq
    have hc : Fintype.card ↥(C2 : Set V) = C2.card := Fintype.card_coe C2
    omega
  have hcardV : Fintype.card V = C1.card + C2.card + 2 := by
    have hun : (C1 ∪ C2 ∪ {s1, s2} : Finset V) = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases hcover x with rfl | rfl | h1 | h2 <;> tauto
    have hd : Disjoint (C1 ∪ C2) ({s1, s2} : Finset V) := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_union.mp h1 with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      · rcases h2 with rfl | rfl <;> [exact hs1C1 h; exact hs2C1 h]
      · rcases h2 with rfl | rfl <;> [exact hs1C2 h; exact hs2C2 h]
    rw [← Finset.card_univ, ← hun, Finset.card_union_of_disjoint hd,
        Finset.card_union_of_disjoint h12, Finset.card_pair hs12]
  have hd_all : ∀ {A B : List V}, (∀ x ∈ A, x ∉ B) → A.Nodup → B.Nodup → (A ++ B).Nodup :=
    fun h hA hB => List.nodup_append.mpr ⟨hA, hB, fun a ha b hb he => h a ha (he ▸ hb)⟩
  -- Split `p1_sub` at `c1 ∈ p1_sub.support`!
  let c1_s : (C1 : Set V) := ⟨c1, hc1⟩
  have hc1_mem : c1_s ∈ p1_sub.support := hp1_ham.mem_support c1_s
  let p2 : G.Walk u2.val v2.val := p2_sub.map (Embedding.induce (C2 : Set V)).toHom
  have hnd_p2 : p2.support.Nodup := by
    change (p2_sub.map (Embedding.induce (C2 : Set V)).toHom).support.Nodup
    rw [Walk.support_map]
    exact hp2_ham.isPath.support_nodup.map Subtype.val_injective
  have hmem_p2 : ∀ x ∈ p2.support, x ∈ C2 := fun x hx => by
    change x ∈ (p2_sub.map (Embedding.induce (C2 : Set V)).toHom).support at hx
    rw [Walk.support_map] at hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property
  by_cases hcu : c1_s = u1
  · -- **`s1 — v1 — ... — c1 — s2 — u2 — ... — v2`**!
    let p1_rev : G.Walk v1.val u1.val := (p1_sub.reverse).map (Embedding.induce (C1 : Set V)).toHom
    have he1 : G.Adj s1 v1.val := hdom1 v1.val v1.property
    have he2 : G.Adj u1.val s2 := (by
      have hv : u1.val = c1 := (congrArg Subtype.val hcu).symm
      rw [hv]; exact hs2c1.symm)
    have he3 : G.Adj s2 u2.val := hdom2 u2.val u2.property
    let p : G.Walk s1 v2.val := Walk.cons he1 (p1_rev.append (Walk.cons he2 (Walk.cons he3 p2)))
    refine ⟨s1, v2.val, p, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    have hlen_p : p.length = 1 + p1_sub.length + 1 + 1 + p2_sub.length := by
      change (p1_rev.append (Walk.cons he2 (Walk.cons he3 p2))).length + 1 = _
      rw [Walk.length_append, Walk.length_cons, Walk.length_cons]
      have h1 : p1_rev.length = p1_sub.length := by
        change (p1_sub.reverse.map _).length = _; rw [Walk.length_map, Walk.length_reverse]
      have h2 : p2.length = p2_sub.length := by
        change (p2_sub.map _).length = _; rw [Walk.length_map]
      rw [h1, h2]; omega
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def]
    have hnd1 : p1_rev.support.Nodup := by
      change (p1_sub.reverse.map (Embedding.induce (C1 : Set V)).toHom).support.Nodup
      rw [Walk.support_map]
      exact hp1_ham.isPath.reverse.support_nodup.map Subtype.val_injective
    have hmem1 : ∀ x ∈ p1_rev.support, x ∈ C1 := fun x hx => by
      change x ∈ (p1_sub.reverse.map (Embedding.induce (C1 : Set V)).toHom).support at hx
      rw [Walk.support_map] at hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property
    have hsup : p.support = [s1] ++ p1_rev.support ++ [s2] ++ p2.support := by
      simp [p, Walk.support_append, Walk.support_cons, List.append_assoc]
    rw [hsup]
    have h1 := hd_all (fun x hx h2 => by
      have hxs := List.mem_singleton.mp hx; exact hs2C2 (hxs ▸ hmem_p2 x h2))
      (List.nodup_singleton s2) hnd_p2
    have h2 := hd_all (fun x hx hb => by
      rcases List.mem_append.mp hb with h | h
      · exact hs2C1 (List.mem_singleton.mp h ▸ hmem1 x hx)
      · exact Finset.disjoint_left.mp h12 (hmem1 x hx) (hmem_p2 x h)) hnd1 h1
    have h3 := hd_all (fun x hx hb => by
      have hxs := List.mem_singleton.mp hx
      rcases List.mem_append.mp hb with h | h
      · exact hs1C1 (hxs ▸ hmem1 x h)
      · rcases List.mem_append.mp h with h' | h'
        · exact hs12 (hxs ▸ List.mem_singleton.mp h')
        · exact hs1C2 (hxs ▸ hmem_p2 x h')) (List.nodup_singleton s1) h2
    simpa only [List.append_assoc] using h3
  · -- **`c1_s ≠ u1`:** split `p1_sub` at `c1_s`, then split `pref` at `z = pref.getVert (pref.length - 1)`!
    let pref : (G.induce (C1 : Set V)).Walk u1 c1_s := p1_sub.takeUntil c1_s hc1_mem
    let suff : (G.induce (C1 : Set V)).Walk c1_s v1 := p1_sub.dropUntil c1_s hc1_mem
    have hpref_len : pref.length + suff.length = p1_sub.length := by
      have h := congrArg Walk.length (p1_sub.take_spec hc1_mem)
      rwa [Walk.length_append] at h
    have hpref_pos : 0 < pref.length := by
      by_contra h0
      have hz0 : pref.length = 0 := by omega
      exact hcu (Walk.eq_of_length_eq_zero hz0).symm
    let z : (C1 : Set V) := pref.getVert (pref.length - 1)
    have hz_mem : z ∈ pref.support := pref.getVert_mem_support (pref.length - 1)
    let pref0 : (G.induce (C1 : Set V)).Walk u1 z := pref.takeUntil z hz_mem
    have hpref0_le : pref0.length ≤ pref.length := Walk.length_takeUntil_le_length pref hz_mem
    have hpref0_eq : pref0.length = pref.length - 1 := by
      have hp_pref : pref.IsPath := hp1_ham.isPath.takeUntil hc1_mem
      have hpos : pref.getVert pref0.length = pref.getVert (pref.length - 1) := by
        have h1 := Walk.getVert_takeUntil hz_mem (le_refl pref0.length)
        rw [Walk.getVert_length pref0] at h1
        exact h1.symm
      exact hp_pref.getVert_injOn hpref0_le (Nat.sub_le pref.length 1) hpos
    let q1 : G.Walk u1.val z.val := pref0.map (Embedding.induce (C1 : Set V)).toHom
    let q2 : G.Walk v1.val c1_s.val := suff.reverse.map (Embedding.induce (C1 : Set V)).toHom
    have he1 : G.Adj z.val s1 := (hdom1 z.val z.property).symm
    have he2 : G.Adj s1 v1.val := hdom1 v1.val v1.property
    have he3 : G.Adj c1_s.val s2 := hs2c1.symm
    have he4 : G.Adj s2 u2.val := hdom2 u2.val u2.property
    let p : G.Walk u1.val v2.val :=
      q1.append (Walk.cons he1 (Walk.cons he2 (q2.append (Walk.cons he3 (Walk.cons he4 p2)))))
    refine ⟨u1.val, v2.val, p, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    have hlen_p : p.length = pref0.length + 1 + 1 + suff.length + 1 + 1 + p2_sub.length := by
      change (q1.append (Walk.cons he1 (Walk.cons he2 (q2.append (Walk.cons he3 (Walk.cons he4 p2)))))).length = _
      simp only [Walk.length_append, Walk.length_cons]
      have hq1 : q1.length = pref0.length := by change (pref0.map _).length = _; rw [Walk.length_map]
      have hq2 : q2.length = suff.length := by
        change (suff.reverse.map _).length = _; rw [Walk.length_map, Walk.length_reverse]
      have hp2l : p2.length = p2_sub.length := by change (p2_sub.map _).length = _; rw [Walk.length_map]
      rw [hq1, hq2, hp2l]; omega
    have hlen_goal : p.length = Fintype.card V - 1 := by
      rw [hlen_p, hpref0_eq, hcardV]; omega
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def]
    have hnd_q1 : q1.support.Nodup := by
      change (pref0.map (Embedding.induce (C1 : Set V)).toHom).support.Nodup
      rw [Walk.support_map]
      exact (hp1_ham.isPath.takeUntil hc1_mem).takeUntil hz_mem |>.support_nodup.map
        Subtype.val_injective
    have hnd_q2 : q2.support.Nodup := by
      change (suff.reverse.map (Embedding.induce (C1 : Set V)).toHom).support.Nodup
      rw [Walk.support_map]
      exact ((hp1_ham.isPath.dropUntil hc1_mem).reverse).support_nodup.map
        Subtype.val_injective
    have hmem_q1 : ∀ x ∈ q1.support, x ∈ C1 := fun x hx => by
      change x ∈ (pref0.map (Embedding.induce (C1 : Set V)).toHom).support at hx
      rw [Walk.support_map] at hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property
    have hmem_q2 : ∀ x ∈ q2.support, x ∈ C1 := fun x hx => by
      change x ∈ (suff.reverse.map (Embedding.induce (C1 : Set V)).toHom).support at hx
      rw [Walk.support_map] at hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property
    have hdisj_q12 : ∀ x ∈ q1.support, x ∉ q2.support := fun x hx1 hx2 => by
      change x ∈ (pref0.map (Embedding.induce (C1 : Set V)).toHom).support at hx1
      change x ∈ (suff.reverse.map (Embedding.induce (C1 : Set V)).toHom).support at hx2
      rw [Walk.support_map] at hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨y1, hy1, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨y2, hy2, he⟩
      have hy_eq : y2 = y1 := Subtype.ext he
      rw [hy_eq] at hy2
      have hp_nd : (pref.support ++ suff.support.tail).Nodup := by
        have := congrArg Walk.support (p1_sub.take_spec hc1_mem)
        rw [Walk.support_append] at this
        change pref.support ++ suff.support.tail = p1_sub.support at this
        rw [this]; exact hp1_ham.isPath.support_nodup
      have h_in_pref : y1 ∈ pref.support := Walk.support_takeUntil_subset_support pref hz_mem hy1
      have h_in_suff : y1 ∈ suff.support := by simpa [Walk.support_reverse] using hy2
      have h_ne_c1 : y1 ≠ c1_s := by
        intro heq; subst heq
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy1
        have hi_pref : pref.getVert i = pref.getVert pref.length := by
          rw [Walk.getVert_length pref]
          exact (Walk.getVert_takeUntil hz_mem hi_le).symm.trans hi_eq
        have hcontra := (hp1_ham.isPath.takeUntil hc1_mem).getVert_injOn
          (show i ≤ pref.length by omega) (le_refl pref.length) hi_pref
        omega
      have h_in_tail : y1 ∈ suff.support.tail := by
        have hhead : ∀ {a b : (C1 : Set V)} (w : (G.induce (C1 : Set V)).Walk a b),
            w.support = a :: w.support.tail := by intro a b w; cases w <;> rfl
        rw [hhead suff] at h_in_suff
        rcases List.mem_cons.mp h_in_suff with h | h
        · exact absurd h h_ne_c1
        · exact h
      exact (List.nodup_append.mp hp_nd).2.2 y1 h_in_pref y1 h_in_tail rfl
    have hsup : p.support = q1.support ++ [s1] ++ q2.support ++ [s2] ++ p2.support := by
      simp [p, Walk.support_append, Walk.support_cons, List.append_assoc]
    rw [hsup]
    have h1 := hd_all (fun x hx h2 => by
      have hxs := List.mem_singleton.mp hx; exact hs2C2 (hxs ▸ hmem_p2 x h2))
      (List.nodup_singleton s2) hnd_p2
    have h2 := hd_all (fun x hx hb => by
      rcases List.mem_append.mp hb with h | h
      · exact hs2C1 (List.mem_singleton.mp h ▸ hmem_q2 x hx)
      · exact Finset.disjoint_left.mp h12 (hmem_q2 x hx) (hmem_p2 x h)) hnd_q2 h1
    have h3 := hd_all (fun x hx hb => by
      have hxs := List.mem_singleton.mp hx
      rcases List.mem_append.mp hb with h | h
      · exact hs1C1 (hxs ▸ hmem_q2 x h)
      · rcases List.mem_append.mp h with h' | h'
        · exact hs12 (hxs ▸ List.mem_singleton.mp h')
        · exact hs1C2 (hxs ▸ hmem_p2 x h')) (List.nodup_singleton s1) h2
    have h4 := hd_all (fun x hx hb => by
      rcases List.mem_append.mp hb with h | h
      · exact hs1C1 (List.mem_singleton.mp h ▸ hmem_q1 x hx)
      · rcases List.mem_append.mp h with h' | h'
        · exact hdisj_q12 x hx h'
        · rcases List.mem_append.mp h' with h'' | h''
          · exact hs2C1 (List.mem_singleton.mp h'' ▸ hmem_q1 x hx)
          · exact Finset.disjoint_left.mp h12 (hmem_q1 x hx) (hmem_p2 x h'')) hnd_q1 h3
    simpa only [List.append_assoc] using h4

end ProofGen.Conjecture199.Kappa2Tree4TwoCompOpp
