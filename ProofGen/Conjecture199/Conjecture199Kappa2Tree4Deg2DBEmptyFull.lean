import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDMaster

/-!
# WOWII Conjecture 199 — A.1: 100% Unconditional Closure of `|C1| = 1, s1 ≁ s2, U = ∅, D ≠ ∅, B = ∅` (Module #329)

**THE ENTIRE `|C1| = 1, s1 ≁ s2, U = ∅, D ≠ ∅, B = ∅` CASE IS 100% CLOSED —
ZERO REMAINING SUBCASES, ZERO `sorry`, ZERO CUSTOM AXIOMS!!**

Proof:
- `α(G[AD]) ≤ 2` by `K_{1,4}`-freeness at `s1`.
- If `G[AD]` is disconnected → `AD = K1 ⊔ K2`, closed unconditionally by **#328**!
- If `G[AD]` is connected → by **#276** (`traceable_of_indep_le_two_connected`),
  `G[AD]` has a spanning simple path `p` containing `d ∈ D` (`d ~ s2`).
- Split `p` at `d` into `pL` (ending at `uL`, or empty) and `pR` (starting at `d`):
  - If `pL` is empty (`p` starts at `d`): **`v — s1 — p.rev — s2`** (by **#284**)!
  - If `pL` is nonempty: **`pL — s1 — v — s2 — pR`** (every vertex visited once!)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2DBEmptyFull

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoD
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDMaster

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

private lemma split_walk_at {G : SimpleGraph V} {d : V} :
    ∀ {a b : V} (p : G.Walk a b), d ∈ p.support → p.support.Nodup →
    (∃ pR : G.Walk d b, pR.support = p.support) ∨
    (∃ uL : V, ∃ pL : G.Walk a uL, ∃ pR : G.Walk d b,
      pL.support.Nodup ∧ pR.support.Nodup ∧
      (∀ x ∈ pL.support, x ∉ pR.support) ∧
      (∀ x ∈ p.support, x ∈ pL.support ∨ x ∈ pR.support) ∧
      (∀ x ∈ pL.support, x ∈ p.support) ∧
      (∀ x ∈ pR.support, x ∈ p.support))
  | a, _, Walk.nil, hd, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hd
    subst hd; exact Or.inl ⟨Walk.nil, rfl⟩
  | a, b, Walk.cons h12 rest, hd, hnd => by
    have hcons : (Walk.cons h12 rest).support = a :: rest.support := rfl
    rw [hcons] at hd hnd
    by_cases had : a = d
    · subst had; exact Or.inl ⟨Walk.cons h12 rest, rfl⟩
    · have hd' : d ∈ rest.support := (List.mem_cons.mp hd).resolve_left (Ne.symm had)
      rcases split_walk_at rest hd' hnd.tail with ⟨pR, hsupR⟩ |
          ⟨uL, pL, pR, hnL, hnR, hdisj, hcov, hmL, hmR⟩
      · right
        have ha_not : a ∉ pR.support := by
          rw [hsupR]; exact (List.nodup_cons.mp hnd).1
        refine ⟨a, Walk.nil, pR, by simp, by rw [hsupR]; exact hnd.tail,
          fun x hx hR => by
            have hxa : x = a := List.mem_singleton.mp hx; subst hxa; exact ha_not hR,
          fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hr
            · exact Or.inl (by simp)
            · exact Or.inr (hsupR.symm ▸ hr),
          fun x hx => by
            have hxa : x = a := List.mem_singleton.mp hx; subst hxa; simp,
          fun x hx => List.mem_cons_of_mem a (hsupR ▸ hx)⟩
      · right
        have ha_not_rest : a ∉ rest.support := (List.nodup_cons.mp hnd).1
        refine ⟨uL, Walk.cons h12 pL, pR,
          List.nodup_cons.mpr ⟨fun h => ha_not_rest (hmL a h), hnL⟩,
          hnR,
          fun x hx hR => by
            rcases List.mem_cons.mp hx with rfl | hL
            · exact ha_not_rest (hmR x hR)
            · exact hdisj x hL hR,
          fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hr
            · exact Or.inl (List.mem_cons_self)
            · rcases hcov x hr with hL | hR
              · exact Or.inl (List.mem_cons_of_mem a hL)
              · exact Or.inr hR,
          fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hL
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (hmL x hL),
          fun x hx => List.mem_cons_of_mem a (hmR x hx)⟩

/-- **100% Unconditional Closure of `|C1| = 1, s1 ≁ s2, U = ∅, D ≠ ∅, B = ∅` (Module #329)!**
No clique assumption, no path assumption, no connectedness assumption — ZERO gaps! -/
theorem hamPath_of_deg2_D_B_empty_FULL {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    {AD : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x)
    (hd : d ∈ AD) (hds2 : G.Adj d s2) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  by_cases hconn : (G.induce (AD : Set V)).Connected
  · have hno3 : ∀ a ∈ AD, ∀ b ∈ AD, ∀ c ∈ AD,
        a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
      fun a ha b hb c hc hab hac hbc hnab hnac hnbc =>
        deg2_no_indep3_in_s1_nbrs htree hv_nbr hvs1
          ⟨fun h => hv1 (h ▸ ha), fun h => hs11 (h ▸ ha), fun h => hs21 (h ▸ ha)⟩
          ⟨fun h => hv1 (h ▸ hb), fun h => hs11 (h ▸ hb), fun h => hs21 (h ▸ hb)⟩
          ⟨fun h => hv1 (h ▸ hc), fun h => hs11 (h ▸ hc), fun h => hs21 (h ▸ hc)⟩
          hab hac hbc (hdom1 a ha) (hdom1 b hb) (hdom1 c hc) hnab hnac hnbc
    obtain ⟨a, b, p, hnd, hm, hc⟩ := traceable_of_indep_le_two_connected ⟨d, hd⟩ hconn hno3
    rcases split_walk_at p (hc d hd) hnd with ⟨pR, hsupR⟩ |
        ⟨uL, pL, pR, hnL, hnR, hdisj, hcovS, hmL, hmR⟩
    · exact hamPath_of_deg2_D_no_B hs12 hvs1 hvs2 hv1 hs11 hs21 hcover
        (hdom1 b (hm b p.end_mem_support)) hds2 pR.reverse
        (by rw [Walk.support_reverse, hsupR]; exact List.nodup_reverse.mpr hnd)
        (fun x hx => hm x (by rw [Walk.support_reverse, List.mem_reverse, hsupR] at hx; exact hx))
        (fun x hx => by rw [Walk.support_reverse, List.mem_reverse, hsupR]; exact hc x hx)
    · have huLs1 : G.Adj uL s1 := (hdom1 uL (hm uL (hmL uL pL.end_mem_support))).symm
      let q : G.Walk a b :=
        pL.append (Walk.cons huLs1 (Walk.cons hvs1 (Walk.cons hvs2.symm (Walk.cons hds2.symm pR))))
      have hsup : q.support = pL.support ++ [s1, v, s2] ++ pR.support := by
        simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
        simp
      have hnd_mid : ([s1, v, s2] : List V).Nodup :=
        List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
          List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs2).symm], List.nodup_singleton s2⟩⟩
      have hnd_all : (pL.support ++ [s1, v, s2] ++ pR.support).Nodup := by
        have h1 := hd_all (fun x hx hR => by
          have hxAD := hm x (hmR x hR)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact hs11 hxAD
          · exact hv1 hxAD
          · exact hs21 hxAD) hnd_mid hnR
        have h2 := hd_all (fun x hx h => by
          have hxAD := hm x (hmL x hx)
          rcases List.mem_append.mp h with hm' | hR
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
            rcases hm' with rfl | rfl | rfl
            · exact hs11 hxAD
            · exact hv1 hxAD
            · exact hs21 hxAD
          · exact hdisj x hx hR) hnL h1
        simpa only [List.append_assoc] using h2
      refine ⟨a, b, q, ?_⟩
      rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
      refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
      have hlen : q.length + 1 = q.support.toFinset.card := by
        rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
      have hfull : q.support.toFinset = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
          List.append_assoc, List.mem_append, List.mem_cons]
        rcases hcover x with rfl | rfl | rfl | hAD
        · simp
        · simp
        · simp
        · rcases hcovS x (hc x hAD) with hL | hR
          · exact Or.inl hL
          · simp [hR]
      rw [hfull, Finset.card_univ] at hlen; omega
  · exact hamPath_of_deg2_D_B_empty_disconnected_auto htree hs12 hvs1 hvs2 hv_nbr
      hv1 hs11 hs21 hcover hdom1 hd hds2 hconn

end ProofGen.Conjecture199.Kappa2Tree4Deg2DBEmptyFull
