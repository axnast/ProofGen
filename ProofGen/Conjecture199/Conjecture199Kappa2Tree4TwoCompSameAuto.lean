import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompSameClose

/-!
# WOWII Conjecture 199 — A.1: 100% Unconditional Closure of ALL Same-Domination `2`-Cuts (Module #335)

**ENTIRE `s1` DOMINATES BOTH `C1` AND `C2` (`2`-cut `{s1, s2}`, `TreeLe G 4`)
IS 100% UNCONDITIONALLY CLOSED — ZERO CLIQUE, PATH, OR `u1, u2` ASSUMPTIONS!!**

Proof (5 lines!):
1. By **#334** (`two_cut_same_dom_at_least_one_clique`), at least one of `C1, C2`
   is a clique (w.l.o.g. `C1`).
2. By `2`-connectivity (`2 ≤ vertexConnectivity G`), `s2` has a neighbor
   `u1 ∈ C1` AND a neighbor `u2 ∈ C2`!
3. By `K_{1,4}`-freeness at `s1`, `α(G[C2]) ≤ 2` → by **#276**, `G[C2]` has a
   spanning simple path `p2`!
4. Split `p2` at `u2`:
   - If `u2` is the start of `p2`: **`(clique C1 ending at u1) — s2 — p2 — s1`**!
   - If `p2 = pL — (u2 — pR)`: **`pL — s1 — (clique C1 ending at u1) — s2 — (u2 — pR)`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompSameAuto

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose
open ProofGen.Conjecture199.Kappa2Tree4TwoCompSameClose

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
  | _, _, Walk.nil, hd, _ => by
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
            · exact Or.inl List.mem_cons_self
            · rcases hcov x hr with hL | hR
              · exact Or.inl (List.mem_cons_of_mem a hL)
              · exact Or.inr hR,
          fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hL
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (hmL x hL),
          fun x hx => List.mem_cons_of_mem a (hmR x hx)⟩

/-- Helper: when `C1` is a clique, `G[C2]` is traceable (`p2`), `s1` dominates
`C1 ∪ C2`, `u1 ∈ C1` hits `s2`, and `u2 ∈ C2` hits `s2`, `G` is Hamiltonian-path
traceable! -/
private lemma hamPath_clique_and_trace_same_dom {G : SimpleGraph V}
    {s1 s2 u1 u2 : V} (hs12 : s1 ≠ s2)
    {C1 C2 : Finset V}
    (hs1C1 : s1 ∉ C1) (hs2C1 : s2 ∉ C1)
    (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (hd12 : Disjoint C1 C2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ C2)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2 : ∀ x ∈ C2, G.Adj s1 x)
    (hcl1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → G.Adj a b)
    (hu1 : u1 ∈ C1) (hu2 : u2 ∈ C2)
    (hu1s2 : G.Adj u1 s2) (hs2u2 : G.Adj s2 u2)
    {a b : V} (p2 : G.Walk a b) (hnd2 : p2.support.Nodup)
    (hm2 : ∀ x ∈ p2.support, x ∈ C2) (hc2 : ∀ x ∈ C2, x ∈ p2.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨a1, p1, hn1, hm1, hc1⟩ := clique_walk_ending_at hu1 hcl1
  rcases split_walk_at p2 (hc2 u2 hu2) hnd2 with ⟨pR, hsupR⟩ |
      ⟨uL, pL, pR, hnL, hnR, hLR, hcovS, hmL, hmR⟩
  · have hbs1 : G.Adj b s1 := (hdom2 b (hm2 b p2.end_mem_support)).symm
    let q : G.Walk a1 s1 := p1.append (Walk.cons hu1s2 (Walk.cons hs2u2 (pR.append (Walk.cons hbs1 Walk.nil))))
    have hsup : q.support = p1.support ++ [s2] ++ pR.support ++ [s1] := by
      simp only [q, Walk.support_append, Walk.support_cons, Walk.support_nil,
        List.tail_cons, List.append_assoc]
      simp
    have hnd_all : (p1.support ++ [s2] ++ pR.support ++ [s1]).Nodup := by
      have h1 := hd_all (fun x hx h => by
        have hs : x = s1 := List.mem_singleton.mp h; subst hs
        exact hs1C2 (hm2 x (hsupR ▸ hx))) (by rw [hsupR]; exact hnd2) (List.nodup_singleton s1)
      have h2 := hd_all (fun x hx h => by
        have hs : x = s2 := List.mem_singleton.mp hx; subst hs
        rcases List.mem_append.mp h with hR | hs1
        · exact hs2C2 (hm2 x (hsupR ▸ hR))
        · exact hs12.symm (List.mem_singleton.mp hs1)) (List.nodup_singleton s2) h1
      have h3 := hd_all (fun x hx h => by
        have hx1 := hm1 x hx
        rcases List.mem_append.mp h with hs | h'
        · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hs2C1 hx1
        · rcases List.mem_append.mp h' with hR | hs1
          · exact Finset.disjoint_left.mp hd12 hx1 (hm2 x (hsupR ▸ hR))
          · have hs' : x = s1 := List.mem_singleton.mp hs1; subst hs'; exact hs1C1 hx1) hn1 h2
      simpa only [List.append_assoc] using h3
    refine ⟨a1, s1, q, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
    have hlen : q.length + 1 = q.support.toFinset.card := by
      rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
    have hfull : q.support.toFinset = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
        List.append_assoc, List.mem_append, List.mem_singleton]
      rcases hcover x with rfl | rfl | h1 | h2
      · simp
      · simp
      · exact Or.inl (hc1 x h1)
      · exact Or.inr (Or.inr (Or.inl (hsupR.symm ▸ hc2 x h2)))
    rw [hfull, Finset.card_univ] at hlen; omega
  · have huLs1 : G.Adj uL s1 := (hdom2 uL (hm2 uL (hmL uL pL.end_mem_support))).symm
    have hs1a1 : G.Adj s1 a1 := hdom1 a1 (hm1 a1 p1.start_mem_support)
    let q : G.Walk a b :=
      pL.append (Walk.cons huLs1 (Walk.cons hs1a1 (p1.append (Walk.cons hu1s2 (Walk.cons hs2u2 pR)))))
    have hsup : q.support = pL.support ++ [s1] ++ p1.support ++ [s2] ++ pR.support := by
      simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
      simp
    have hnd_all : (pL.support ++ [s1] ++ p1.support ++ [s2] ++ pR.support).Nodup := by
      have h1 := hd_all (fun x hx hR => by
        have hs : x = s2 := List.mem_singleton.mp hx; subst hs
        exact hs2C2 (hm2 x (hmR x hR))) (List.nodup_singleton s2) hnR
      have h2 := hd_all (fun x hx h => by
        have hx1 := hm1 x hx
        rcases List.mem_append.mp h with hs | hR
        · have hs' : x = s2 := List.mem_singleton.mp hs; subst hs'; exact hs2C1 hx1
        · exact Finset.disjoint_left.mp hd12 hx1 (hm2 x (hmR x hR))) hn1 h1
      have h3 := hd_all (fun x hx h => by
        have hs : x = s1 := List.mem_singleton.mp hx; subst hs
        rcases List.mem_append.mp h with h1' | h'
        · exact hs1C1 (hm1 x h1')
        · rcases List.mem_append.mp h' with hs2 | hR
          · exact hs12 (List.mem_singleton.mp hs2)
          · exact hs1C2 (hm2 x (hmR x hR))) (List.nodup_singleton s1) h2
      have h4 := hd_all (fun x hx h => by
        have hx2 := hm2 x (hmL x hx)
        rcases List.mem_append.mp h with hs1 | h'
        · have hs' : x = s1 := List.mem_singleton.mp hs1; subst hs'; exact hs1C2 hx2
        · rcases List.mem_append.mp h' with h1' | h''
          · exact Finset.disjoint_left.mp hd12 (hm1 x h1') hx2
          · rcases List.mem_append.mp h'' with hs2 | hR
            · have hs' : x = s2 := List.mem_singleton.mp hs2; subst hs'; exact hs2C2 hx2
            · exact hLR x hx hR) hnL h3
      simpa only [List.append_assoc] using h4
    refine ⟨a, b, q, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
    have hlen : q.length + 1 = q.support.toFinset.card := by
      rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
    have hfull : q.support.toFinset = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
        List.append_assoc, List.mem_append, List.mem_singleton]
      rcases hcover x with rfl | rfl | h1 | h2
      · simp
      · simp
      · exact Or.inr (Or.inr (Or.inl (hc1 x h1)))
      · rcases hcovS x (hc2 x h2) with hL | hR
        · exact Or.inl hL
        · simp [hR]
    rw [hfull, Finset.card_univ] at hlen; omega

/-- **100% Unconditional Closure of ALL Same-Domination `2`-Cuts (Module #335):**
When `G` is `2`-connected with `TreeLe G 4`, `{s1, s2}` separates `G` into two
disjoint nonempty closed connected components `C1, C2`, and `s1` dominates BOTH
`C1` and `C2`, **`G` unconditionally has a Hamiltonian path!** -/
theorem hamPath_of_two_cut_same_dom_FULL {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {s1 s2 : V} (hs12 : s1 ≠ s2)
    {C1 C2 : Finset V} (hC1ne : C1.Nonempty) (hC2ne : C2.Nonempty)
    (hC1conn : (G.induce (C1 : Set V)).Connected)
    (hC2conn : (G.induce (C2 : Set V)).Connected)
    (hs1C1 : s1 ∉ C1) (hs2C1 : s2 ∉ C1)
    (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (hd12 : Disjoint C1 C2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ C2)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2 : ∀ x ∈ C2, G.Adj s1 x)
    (hno_cross : ∀ x ∈ C1, ∀ y ∈ C2, ¬ G.Adj x y)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hclosed2 : ∀ x ∈ C2, ∀ y : V, y ∉ C2 → G.Adj x y → y = s1 ∨ y = s2) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  have hs2_in : ∀ {A B : Finset V}, A.Nonempty → B.Nonempty →
      s1 ∉ A → s1 ∉ B → Disjoint A B →
      (∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y → y = s1 ∨ y = s2) →
      ∃ u ∈ A, G.Adj u s2 := fun {A B} hAne hBne hs1A hs1B hAB hcl => by
    by_contra hno; push Not at hno
    let S1 : Finset V := {s1}
    have hnc : ¬ (G.induce (S1 : Set V)ᶜ).Connected := by
      intro hconn
      obtain ⟨a0, ha0⟩ := hAne; obtain ⟨b0, hb0⟩ := hBne
      obtain ⟨p⟩ := hconn.preconnected
        ⟨a0, fun h => hs1A (Finset.mem_singleton.mp h ▸ ha0)⟩
        ⟨b0, fun h => hs1B (Finset.mem_singleton.mp h ▸ hb0)⟩
      have hw : ∀ {x y : ↥(S1 : Set V)ᶜ} (q : (G.induce (S1 : Set V)ᶜ).Walk x y),
          x.val ∈ A → y.val ∉ A → False := by
        intro x y q
        induction q with
        | nil => intro hx hnx; exact hnx hx
        | @cons x1 x2 _ h12 _ ih =>
          intro hx1 hny
          by_cases hx2 : x2.val ∈ A
          · exact ih hx2 hny
          · rcases hcl x1.val hx1 x2.val hx2 h12 with he | he
            · exact x2.property (show x2.val ∈ S1 from Finset.mem_singleton.mpr he)
            · exact hno x1.val hx1 (he ▸ h12)
      exact hw p ha0 (Finset.disjoint_left.mp hAB.symm hb0)
    have hκ_le : vertexConnectivity G ≤ S1.card := by
      unfold vertexConnectivity; rw [ite_eq_left hG]
      exact Nat.sInf_le ⟨S1, rfl, Or.inl hnc⟩
    have hS1c : S1.card = 1 := Finset.card_singleton s1
    omega
  obtain ⟨u1, hu1, hu1s2⟩ := hs2_in hC1ne hC2ne hs1C1 hs1C2 hd12 hclosed1
  obtain ⟨u2, hu2, hu2s2⟩ := hs2_in hC2ne hC1ne hs1C2 hs1C1 hd12.symm hclosed2
  have hno3_in : ∀ {A B : Finset V}, B.Nonempty → s1 ∉ A → s1 ∉ B → Disjoint A B →
      (∀ x ∈ A, G.Adj s1 x) → (∀ x ∈ B, G.Adj s1 x) →
      (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) →
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
        a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
    fun hBne hs1A hs1B hAB hdA hdB hnc a ha b hb c hc hab hac hbc hnab hnac hnbc => by
      obtain ⟨b0, hb0⟩ := hBne
      let S : Finset V := {a, b, c, b0}
      have hs1S : s1 ∉ S := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hs1A (h ▸ ha), fun h => hs1A (h ▸ hb),
               fun h => hs1A (h ▸ hc), fun h => hs1B (h ▸ hb0)⟩
      have hSind : G.IsIndepSet (S : Set V) := by
        intro x hx y hy hxy hadj
        simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · exact hxy rfl
        · exact hnab hadj
        · exact hnac hadj
        · exact hnc _ ha _ hb0 hadj
        · exact hnab hadj.symm
        · exact hxy rfl
        · exact hnbc hadj
        · exact hnc _ hb _ hb0 hadj
        · exact hnac hadj.symm
        · exact hnbc hadj.symm
        · exact hxy rfl
        · exact hnc _ hc _ hb0 hadj
        · exact hnc _ ha _ hb0 hadj.symm
        · exact hnc _ hb _ hb0 hadj.symm
        · exact hnc _ hc _ hb0 hadj.symm
        · exact hxy rfl
      have hle := indep_nbrs_le_three_of_tree_le_4 htree hs1S hSind (fun x hx => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hdA _ ha
        · exact hdA _ hb
        · exact hdA _ hc
        · exact hdB _ hb0)
      have hcard : S.card = 4 := by
        have h1 : a ∉ ({b, c, b0} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hab, hac, fun h => Finset.disjoint_left.mp hAB ha (h ▸ hb0)⟩
        have h2 : b ∉ ({c, b0} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hbc, fun h => Finset.disjoint_left.mp hAB hb (h ▸ hb0)⟩
        have h3 : c ≠ b0 := fun h => Finset.disjoint_left.mp hAB hc (h ▸ hb0)
        change (insert a (insert b ({c, b0} : Finset V))).card = 4
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]
      omega
  rcases two_cut_same_dom_at_least_one_clique htree hs1C1 hs1C2 hd12 hdom1 hdom2 hno_cross with
      hcl1 | hcl2
  · obtain ⟨a, b, p2, hn2, hm2, hc2⟩ :=
      traceable_of_indep_le_two_connected hC2ne hC2conn
        (hno3_in hC1ne hs1C2 hs1C1 hd12.symm hdom2 hdom1 (fun x hx y hy h => hno_cross y hy x hx h.symm))
    exact hamPath_clique_and_trace_same_dom hs12 hs1C1 hs2C1 hs1C2 hs2C2 hd12 hcover
      hdom1 hdom2 hcl1 hu1 hu2 hu1s2 hu2s2.symm p2 hn2 hm2 hc2
  · obtain ⟨a, b, p1, hn1, hm1, hc1⟩ :=
      traceable_of_indep_le_two_connected hC1ne hC1conn
        (hno3_in hC2ne hs1C1 hs1C2 hd12 hdom1 hdom2 hno_cross)
    exact hamPath_clique_and_trace_same_dom hs12 hs1C2 hs2C2 hs1C1 hs2C1 hd12.symm
      (fun x => by rcases hcover x with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
        exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))])
      hdom2 hdom1 hcl2 hu2 hu1 hu2s2 hu1s2.symm p1 hn1 hm1 hc1

end ProofGen.Conjecture199.Kappa2Tree4TwoCompSameAuto
