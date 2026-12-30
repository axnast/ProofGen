import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjAndU
import ProofGen.Conjecture199.Conjecture199ChvatalErdos

/-!
# WOWII Conjecture 199 — A.1: Complete Unconditional Closure of `|C1| = 1, U = ∅, D = ∅, s1 ≁ s2` (Module #276)

Unconditionally closes **ALL** graphs with `TreeLe G 4`, a degree-`2` vertex `v`
(`N(v) = {s1, s2}`, `s1 ≠ s2`, `¬ G.Adj s1 s2`), and `V = {v, s1, s2} ∪ A ∪ B`
where `A = N_{C2}(s1) ≠ ∅`, `B = N_{C2}(s2) ≠ ∅`, `A ∩ B = ∅`, and every `a ∈ A`
is adjacent to every `b ∈ B`:

1. **`traceable_of_indep_le_two_connected`**:
   Every nonempty connected induced subgraph `G[S]` with NO independent set of
   size `3` admits a spanning simple path `p : G.Walk a b` covering `S` exactly
   (via Chvátal–Erdős `hamPath_of_alpha_le_kappa_add_one`!).
2. **`hamPath_of_deg2_AB_traceable_or_two_cliques`**:
   General Hamiltonian path splicer when each of `A, B` is either traceable
   (one spanning path) or a disjoint union of two nonempty cliques (all 4 cases:
   `v — s1 — pA — pB — s2`, `pA — s1 — v — s2 — pB1 — pA2`, etc.).
3. **`hamPath_of_deg2_no_U_no_D_full`**:
   **100% unconditional closure** of `|C1| = 1, U = ∅, D = ∅, s1 ≁ s2`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2Close

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4TwoCompSplice
open ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoD

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma list_clique_walk {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (_hnd : L.Nodup)
      (_hclique : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b),
    ∃ (p : G.Walk (L.head hL) (L.getLast hL)), p.support = L
  | [], hL, _, _ => absurd rfl hL
  | [_], _, _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: rest, _, hnd, hclique => by
    obtain ⟨p', hp'⟩ := list_clique_walk (b :: rest) (by simp) hnd.tail
      (fun x hx y hy hxy => hclique x (by simp [hx]) y (by simp [hy]) hxy)
    have hne : a ≠ b := fun he => (List.nodup_cons.mp hnd).1 (he ▸ by simp)
    exact ⟨Walk.cons (hclique a (by simp) b (by simp) hne) p', by
      change a :: p'.support = a :: b :: rest; rw [hp']⟩

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- Any nonempty connected induced subgraph `G[S]` with NO independent set of size `3`
admits a spanning simple path in `G` whose support covers `S` exactly. -/
theorem traceable_of_indep_le_two_connected {G : SimpleGraph V}
    {S : Finset V} (hSne : S.Nonempty)
    (hconn : (G.induce (S : Set V)).Connected)
    (hno3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False) :
    ∃ a b : V, ∃ p : G.Walk a b,
      p.support.Nodup ∧ (∀ x ∈ p.support, x ∈ S) ∧ (∀ x ∈ S, x ∈ p.support) := by
  classical
  by_cases hcard1 : S.card ≤ 1
  · obtain ⟨s0, hs0⟩ := hSne
    have hSeq : S = {s0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hs0, fun x hx => (Finset.card_le_one.mp hcard1) x hx s0 hs0⟩
    exact ⟨s0, s0, Walk.nil, by simp, fun x hx => by simp at hx; rwa [hx],
      fun x hx => by rw [hSeq] at hx; simp [Finset.mem_singleton.mp hx]⟩
  have hcard2 : 2 ≤ Fintype.card ↥(S : Set V) := by
    have h2 : 2 ≤ S.card := by omega
    rwa [← Fintype.card_coe S] at h2
  let H := G.induce (S : Set V)
  have hα : H.indepNum ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ H.indepNum := by omega
    obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ I.card by rw [hI.card_eq]; exact h3)
    obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have ha : a ∈ I := hTsub (by rw [hTeq]; simp)
    have hb : b ∈ I := hTsub (by rw [hTeq]; simp)
    have hc : c ∈ I := hTsub (by rw [hTeq]; simp)
    have hnab : ¬ G.Adj a.val b.val := fun h => hI.isIndepSet ha hb hab h
    have hnac : ¬ G.Adj a.val c.val := fun h => hI.isIndepSet ha hc hac h
    have hnbc : ¬ G.Adj b.val c.val := fun h => hI.isIndepSet hb hc hbc h
    exact hno3 a.val a.property b.val b.property c.val c.property
      (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr hac) (Subtype.coe_ne_coe.mpr hbc)
      hnab hnac hnbc
  have hκ1 : 1 ≤ vertexConnectivity H := by
    unfold vertexConnectivity
    rw [ite_eq_left hconn]
    apply le_csInf
    · refine ⟨Fintype.card ↥(S : Set V) - 1, ?_⟩
      obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq
        (show Fintype.card ↥(S : Set V) - 1 ≤ (Finset.univ : Finset ↥(S : Set V)).card by
          simp [Finset.card_univ])
      exact ⟨T, hT, Or.inr hT⟩
    · rintro k ⟨T, hTk, hsep⟩
      by_contra hk0
      have hT0 : T.card = 0 := by omega
      have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
      rcases hsep with hnc | hbig
      · apply hnc
        exact {
          preconnected := fun u w => by
            obtain ⟨p⟩ := hconn.preconnected u.val w.val
            have hlift : ∀ {x y : ↥(S : Set V)} (q : H.Walk x y),
                (H.induce (T : Set ↥(S : Set V))ᶜ).Reachable
                  ⟨x, by simp [hTe]⟩ ⟨y, by simp [hTe]⟩ := by
              intro x y q
              induction q with
              | nil => exact Reachable.refl _
              | @cons x1 x2 _ h12 _ ih =>
                exact Reachable.trans ⟨Walk.cons
                  (show (H.induce (T : Set ↥(S : Set V))ᶜ).Adj
                    ⟨x1, by simp [hTe]⟩ ⟨x2, by simp [hTe]⟩ from h12) Walk.nil⟩ ih
            exact hlift p
          nonempty := ⟨⟨⟨hSne.choose, hSne.choose_spec⟩, by simp [hTe]⟩⟩
        }
      · omega
  obtain ⟨u, w, pH, hpH⟩ := hamPath_of_alpha_le_kappa_add_one H hconn (by omega)
  let p : G.Walk u.val w.val := pH.map (Embedding.induce (S : Set V)).toHom
  have hsup : p.support = pH.support.map Subtype.val := by
    change (pH.map (Embedding.induce (S : Set V)).toHom).support = _
    rw [Walk.support_map]; rfl
  refine ⟨u.val, w.val, p, ?_, ?_, ?_⟩
  · rw [hsup]; exact hpH.isPath.support_nodup.map Subtype.val_injective
  · intro x hx
    rw [hsup] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property
  · intro x hx
    rw [hsup]
    have hmem : (⟨x, hx⟩ : ↥(S : Set V)) ∈ pH.support := by
      have hcnt : List.count (⟨x, hx⟩ : ↥(S : Set V)) pH.support = 1 := by
        convert hpH ⟨x, hx⟩
      exact List.count_pos_iff.mp (by omega)
    exact List.mem_map.mpr ⟨⟨x, hx⟩, hmem, rfl⟩

/-- Explicit Hamiltonian path of `G` when `V = {v, s1, s2} ∪ A ∪ B`, `v ~ s1, s2`,
`s1` dominates `A`, `s2` dominates `B`, every `a ∈ A` is adjacent to every `b ∈ B`,
and each of `A, B` is either traceable or a disjoint union of two nonempty cliques. -/
theorem hamPath_of_deg2_AB_traceable_or_two_cliques {G : SimpleGraph V}
    {v s1 s2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {A B : Finset V}
    (hvA : v ∉ A) (hs1A : s1 ∉ A) (hs2A : s2 ∉ A)
    (hvB : v ∉ B) (hs1B : s1 ∉ B) (hs2B : s2 ∉ B)
    (hAB_disj : Disjoint A B)
    (hdomA : ∀ a ∈ A, G.Adj s1 a)
    (hdomB : ∀ b ∈ B, G.Adj s2 b)
    (hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ A ∨ x ∈ B)
    (hA : (∃ a1 a2 : V, ∃ p : G.Walk a1 a2,
        p.support.Nodup ∧ (∀ x ∈ p.support, x ∈ A) ∧ (∀ x ∈ A, x ∈ p.support)) ∨
      ∃ A1 A2 : Finset V, A1.Nonempty ∧ A2.Nonempty ∧ Disjoint A1 A2 ∧ A1 ∪ A2 = A ∧
        (∀ x ∈ A1, ∀ y ∈ A1, x ≠ y → G.Adj x y) ∧
        (∀ x ∈ A2, ∀ y ∈ A2, x ≠ y → G.Adj x y))
    (hB : (∃ b1 b2 : V, ∃ p : G.Walk b1 b2,
        p.support.Nodup ∧ (∀ x ∈ p.support, x ∈ B) ∧ (∀ x ∈ B, x ∈ p.support)) ∨
      ∃ B1 B2 : Finset V, B1.Nonempty ∧ B2.Nonempty ∧ Disjoint B1 B2 ∧ B1 ∪ B2 = B ∧
        (∀ x ∈ B1, ∀ y ∈ B1, x ≠ y → G.Adj x y) ∧
        (∀ x ∈ B2, ∀ y ∈ B2, x ≠ y → G.Adj x y)) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  classical
  have hsingle : ∀ {a b : V} (p : G.Walk a b),
      p.support.Nodup → (∀ x ∈ p.support, x ∈ A ∪ B) →
      (∀ x ∈ A ∪ B, x ∈ p.support) → G.Adj s1 a → G.Adj b s2 →
      ∃ u w : V, ∃ q : G.Walk u w, q.IsHamiltonian := fun p hnd hmem hcov ha hs => by
    let q : G.Walk v s2 := Walk.cons hvs1.symm (Walk.cons ha (p.append (Walk.cons hs Walk.nil)))
    have hsup : q.support = [v, s1] ++ p.support ++ [s2] := by
      simp only [q, Walk.support_cons, Walk.support_append, Walk.support_nil,
        List.tail_cons, List.append_assoc]
      simp
    have hnd_all : ([v, s1] ++ p.support ++ [s2]).Nodup := by
      have h1 := hd_all (fun x hx h2 => by
        have hxs := List.mem_singleton.mp h2
        rcases Finset.mem_union.mp (hmem x hx) with h | h <;>
          [exact hs2A (hxs ▸ h); exact hs2B (hxs ▸ h)])
        hnd (List.nodup_singleton s2)
      have h2 := hd_all (fun x hx hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases List.mem_append.mp hb with h | h
        · rcases Finset.mem_union.mp (hmem x h) with ha' | hb'
          · rcases hx with rfl | rfl
            · exact hvA ha'
            · exact hs1A ha'
          · rcases hx with rfl | rfl
            · exact hvB hb'
            · exact hs1B hb'
        · have hs2x := List.mem_singleton.mp h
          rcases hx with rfl | rfl
          · exact G.ne_of_adj hvs2 hs2x.symm
          · exact hs12 hs2x)
        (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h1
      simpa only [List.append_assoc] using h2
    refine ⟨v, s2, q, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
    have hlen : q.length + 1 = q.support.toFinset.card := by
      rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
    have hfull : q.support.toFinset = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
        List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton, or_false]
      rcases hcover x with rfl | rfl | rfl | h1 | h2
      · simp
      · simp
      · simp
      · exact Or.inr (Or.inl (hcov x (Finset.mem_union_left B h1)))
      · exact Or.inr (Or.inl (hcov x (Finset.mem_union_right A h2)))
    rw [hfull, Finset.card_univ] at hlen; omega
  have hsplice : ∀ {a1 a2 b1 b2 : V} (pA : G.Walk a1 a2) (pB : G.Walk b1 b2),
      pA.support.Nodup → pB.support.Nodup →
      (∀ x ∈ pA.support, x ∈ A ∪ B) → (∀ x ∈ pB.support, x ∈ A ∪ B) →
      (∀ x ∈ pA.support, x ∉ pB.support) →
      (∀ x ∈ A ∪ B, x ∈ pA.support ∨ x ∈ pB.support) →
      G.Adj a2 s1 → G.Adj s2 b1 →
      ∃ u w : V, ∃ p : G.Walk u w, p.IsHamiltonian := fun pA pB hAn hBn hAm hBm hdisj hcov ha hs =>
    hamPath_of_clique_C1_and_insert_between_s1_s2 hs12 (Finset.singleton_nonempty v)
      (by simp [G.ne_of_adj hvs1]) (by simp [G.ne_of_adj hvs2])
      (by simp [hs1A, hs1B]) (by simp [hs2A, hs2B])
      (Finset.disjoint_singleton_left.mpr (by simp [hvA, hvB]))
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hvs1)
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hvs2)
      (fun a ha' b hb' hab => absurd ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm) hab)
      (fun x => by
        rcases hcover x with rfl | rfl | rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton_self x)))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left B h1)))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right A h2))))
      pA pB hAn hBn hAm hBm hdisj hcov ha hs
  rcases hA with ⟨a1, a2, pA, hpAnd, hpAm, hpAc⟩ | ⟨A1, A2, hA1ne, hA2ne, hA12, hAun, hA1cl, hA2cl⟩ <;>
  rcases hB with ⟨b1, b2, pB, hpBnd, hpBm, hpBc⟩ | ⟨B1, B2, hB1ne, hB2ne, hB12, hBun, hB1cl, hB2cl⟩
  · -- Case 1: `pA` spans `A`, `pB` spans `B` → `v — s1 — pA — pB — s2`!
    have ha2b1 : G.Adj a2 b1 := hAB_adj a2 (hpAm a2 pA.end_mem_support) b1 (hpBm b1 pB.start_mem_support)
    let p := pA.append (Walk.cons ha2b1 pB)
    have hsup : p.support = pA.support ++ pB.support := by
      simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons]
    exact hsingle p
      (by rw [hsup]; exact hd_all (fun x hx h2 => Finset.disjoint_left.mp hAB_disj (hpAm x hx) (hpBm x h2)) hpAnd hpBnd)
      (fun x hx => by
        rw [hsup] at hx
        rcases List.mem_append.mp hx with h | h
        · exact Finset.mem_union_left B (hpAm x h)
        · exact Finset.mem_union_right A (hpBm x h))
      (fun x hx => by
        rw [hsup]
        rcases Finset.mem_union.mp hx with h | h
        · exact List.mem_append_left _ (hpAc x h)
        · exact List.mem_append_right _ (hpBc x h))
      (hdomA a1 (hpAm a1 pA.start_mem_support))
      (hdomB b2 (hpBm b2 pB.end_mem_support)).symm
  · -- Case 2: `pA` spans `A`, `B = B1 ⊔ B2` → `(B2.rev — pA.rev) — s1 — v — s2 — B1`!
    have hB1ne' : B1.toList ≠ [] := by simp [hB1ne.ne_empty]
    have hB2ne' : B2.toList ≠ [] := by simp [hB2ne.ne_empty]
    obtain ⟨pB1, hpB1⟩ := list_clique_walk B1.toList hB1ne' (Finset.nodup_toList B1)
      (fun x hx y hy hxy => hB1cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    obtain ⟨pB2, hpB2⟩ := list_clique_walk B2.toList hB2ne' (Finset.nodup_toList B2)
      (fun x hx y hy hxy => hB2cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    have hAB2 : G.Adj a2 (B2.toList.head hB2ne') :=
      hAB_adj a2 (hpAm a2 pA.end_mem_support) _ (hBun ▸ Finset.mem_union_right B1 (Finset.mem_toList.mp (List.head_mem hB2ne')))
    let pR := pA.append (Walk.cons hAB2 pB2)
    have hsupR : pR.support = pA.support ++ B2.toList := by
      simp only [pR, Walk.support_append, Walk.support_cons, List.tail_cons, hpB2]
    exact hsplice pR.reverse pB1
      (by rw [Walk.support_reverse, hsupR]; exact List.nodup_reverse.mpr (hd_all (fun x hx h2 =>
        Finset.disjoint_left.mp hAB_disj (hpAm x hx) (hBun ▸ Finset.mem_union_right B1 (Finset.mem_toList.mp h2)))
        hpAnd (Finset.nodup_toList B2)))
      (by rw [hpB1]; exact Finset.nodup_toList B1)
      (fun x hx => by
        rw [Walk.support_reverse, List.mem_reverse, hsupR] at hx
        rcases List.mem_append.mp hx with h | h
        · exact Finset.mem_union_left B (hpAm x h)
        · exact Finset.mem_union_right A (hBun ▸ Finset.mem_union_right B1 (Finset.mem_toList.mp h)))
      (fun x hx => by
        rw [hpB1] at hx
        exact Finset.mem_union_right A (hBun ▸ Finset.mem_union_left B2 (Finset.mem_toList.mp hx)))
      (fun x hx1 hx2 => by
        rw [Walk.support_reverse, List.mem_reverse, hsupR] at hx1; rw [hpB1] at hx2
        rcases List.mem_append.mp hx1 with h | h
        · exact Finset.disjoint_left.mp hAB_disj (hpAm x h) (hBun ▸ Finset.mem_union_left B2 (Finset.mem_toList.mp hx2))
        · exact Finset.disjoint_left.mp hB12 (Finset.mem_toList.mp hx2) (Finset.mem_toList.mp h))
      (fun x hx => by
        rcases Finset.mem_union.mp hx with h1 | h2
        · left; rw [Walk.support_reverse, List.mem_reverse, hsupR]; exact List.mem_append_left _ (hpAc x h1)
        · rw [← hBun] at h2; rcases Finset.mem_union.mp h2 with h21 | h22
          · right; rw [hpB1]; exact Finset.mem_toList.mpr h21
          · left; rw [Walk.support_reverse, List.mem_reverse, hsupR]; exact List.mem_append_right _ (Finset.mem_toList.mpr h22))
      (hdomA a1 (hpAm a1 pA.start_mem_support)).symm
      (hdomB _ (hBun ▸ Finset.mem_union_left B2 (Finset.mem_toList.mp (List.head_mem hB1ne'))))
  · -- Case 3: `A = A1 ⊔ A2`, `pB` spans `B` → `A1 — s1 — v — s2 — (pB — A2)`!
    have hA1ne' : A1.toList ≠ [] := by simp [hA1ne.ne_empty]
    have hA2ne' : A2.toList ≠ [] := by simp [hA2ne.ne_empty]
    obtain ⟨pA1, hpA1⟩ := list_clique_walk A1.toList hA1ne' (Finset.nodup_toList A1)
      (fun x hx y hy hxy => hA1cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    obtain ⟨pA2, hpA2⟩ := list_clique_walk A2.toList hA2ne' (Finset.nodup_toList A2)
      (fun x hx y hy hxy => hA2cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    have hBA2 : G.Adj b2 (A2.toList.head hA2ne') :=
      (hAB_adj _ (hAun ▸ Finset.mem_union_right A1 (Finset.mem_toList.mp (List.head_mem hA2ne'))) b2 (hpBm b2 pB.end_mem_support)).symm
    let pR := pB.append (Walk.cons hBA2 pA2)
    have hsupR : pR.support = pB.support ++ A2.toList := by
      simp only [pR, Walk.support_append, Walk.support_cons, List.tail_cons, hpA2]
    exact hsplice pA1 pR
      (by rw [hpA1]; exact Finset.nodup_toList A1)
      (by
        rw [hsupR]
        exact hd_all
          (fun x hx h2 => Finset.disjoint_left.mp hAB_disj (hAun ▸ Finset.mem_union_right A1 (Finset.mem_toList.mp h2)) (hpBm x hx))
          hpBnd
          (Finset.nodup_toList A2))
      (fun x hx => by
        rw [hpA1] at hx
        exact Finset.mem_union_left B (hAun ▸ Finset.mem_union_left A2 (Finset.mem_toList.mp hx)))
      (fun x hx => by
        rw [hsupR] at hx
        rcases List.mem_append.mp hx with h | h
        · exact Finset.mem_union_right A (hpBm x h)
        · exact Finset.mem_union_left B (hAun ▸ Finset.mem_union_right A1 (Finset.mem_toList.mp h)))
      (fun x hx1 hx2 => by
        rw [hpA1] at hx1; rw [hsupR] at hx2
        rcases List.mem_append.mp hx2 with h | h
        · exact Finset.disjoint_left.mp hAB_disj (hAun ▸ Finset.mem_union_left A2 (Finset.mem_toList.mp hx1)) (hpBm x h)
        · exact Finset.disjoint_left.mp hA12 (Finset.mem_toList.mp hx1) (Finset.mem_toList.mp h))
      (fun x hx => by
        rcases Finset.mem_union.mp hx with h1 | h2
        · rw [← hAun] at h1; rcases Finset.mem_union.mp h1 with h11 | h12
          · left; rw [hpA1]; exact Finset.mem_toList.mpr h11
          · right; rw [hsupR]; exact List.mem_append_right _ (Finset.mem_toList.mpr h12)
        · right; rw [hsupR]; exact List.mem_append_left _ (hpBc x h2))
      (hdomA _ (hAun ▸ Finset.mem_union_left A2 (Finset.mem_toList.mp (List.getLast_mem hA1ne')))).symm
      (hdomB b1 (hpBm b1 pB.start_mem_support))
  · -- Case 4: `A = A1 ⊔ A2`, `B = B1 ⊔ B2` → delegate to #273 `hamPath_of_deg2_AB_cliques`!
    exact hamPath_of_deg2_AB_cliques hs12 hvs1 hvs2
      ⟨A1.toList.head (by simp [hA1ne.ne_empty]), hAun ▸ Finset.mem_union_left A2 (Finset.mem_toList.mp (List.head_mem _))⟩
      ⟨B1.toList.head (by simp [hB1ne.ne_empty]), hBun ▸ Finset.mem_union_left B2 (Finset.mem_toList.mp (List.head_mem _))⟩
      hvA hs1A hs2A hvB hs1B hs2B hAB_disj hdomA hdomB hAB_adj hcover
      (Or.inr ⟨A1, A2, hA1ne, hA2ne, hA12, hAun, hA1cl, hA2cl⟩)
      (Or.inr ⟨B1, B2, hB1ne, hB2ne, hB12, hBun, hB1cl, hB2cl⟩)

/-- **100% Unconditional Closure of `|C1| = 1, U = ∅, D = ∅, s1 ≁ s2` (Module #276):**
For ANY graph `G` with `TreeLe G 4`, a degree-`2` vertex `v` (`N(v) = {s1, s2}`,
`s1 ≠ s2`, `¬ G.Adj s1 s2`), and `V = {v, s1, s2} ∪ A ∪ B` where `A = N(s1) \ {v}`
and `B = N(s2) \ {v}` are nonempty, disjoint, and completely joined to each other,
`G` unconditionally admits a Hamiltonian path! -/
theorem hamPath_of_deg2_no_U_no_D_full {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 : V} (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    {A B : Finset V} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hvA : v ∉ A) (hs1A : s1 ∉ A) (hs2A : s2 ∉ A)
    (hvB : v ∉ B) (hs1B : s1 ∉ B) (hs2B : s2 ∉ B)
    (hAB_disj : Disjoint A B)
    (hdomA : ∀ a ∈ A, G.Adj s1 a)
    (hdomB : ∀ b ∈ B, G.Adj s2 b)
    (hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ A ∨ x ∈ B) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  have hA_no3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
    fun a ha b hb c hc hab hac hbc hnab hnac hnbc =>
      deg2_no_indep3_in_s1_nbrs htree hv_nbr hvs1
        ⟨fun h => hvA (h ▸ ha), fun h => hs1A (h ▸ ha), fun h => hs2A (h ▸ ha)⟩
        ⟨fun h => hvA (h ▸ hb), fun h => hs1A (h ▸ hb), fun h => hs2A (h ▸ hb)⟩
        ⟨fun h => hvA (h ▸ hc), fun h => hs1A (h ▸ hc), fun h => hs2A (h ▸ hc)⟩
        hab hac hbc (hdomA a ha) (hdomA b hb) (hdomA c hc) hnab hnac hnbc
  have hB_no3 : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
    fun a ha b hb c hc hab hac hbc hnab hnac hnbc =>
      deg2_no_indep3_in_s1_nbrs htree (fun w hw => (hv_nbr w hw).symm) hvs2
        ⟨fun h => hvB (h ▸ ha), fun h => hs2B (h ▸ ha), fun h => hs1B (h ▸ ha)⟩
        ⟨fun h => hvB (h ▸ hb), fun h => hs2B (h ▸ hb), fun h => hs1B (h ▸ hb)⟩
        ⟨fun h => hvB (h ▸ hc), fun h => hs2B (h ▸ hc), fun h => hs1B (h ▸ hc)⟩
        hab hac hbc (hdomB a ha) (hdomB b hb) (hdomB c hc) hnab hnac hnbc
  have hA_dich := no_indep3_connected_or_two_cliques hAne hA_no3
  have hB_dich := no_indep3_connected_or_two_cliques hBne hB_no3
  exact hamPath_of_deg2_AB_traceable_or_two_cliques hs12 hvs1 hvs2
    hvA hs1A hs2A hvB hs1B hs2B hAB_disj hdomA hdomB hAB_adj hcover
    (hA_dich.imp (fun hconn => traceable_of_indep_le_two_connected hAne hconn hA_no3) id)
    (hB_dich.imp (fun hconn => traceable_of_indep_le_two_connected hBne hconn hB_no3) id)

end ProofGen.Conjecture199.Kappa2Tree4Deg2Close
