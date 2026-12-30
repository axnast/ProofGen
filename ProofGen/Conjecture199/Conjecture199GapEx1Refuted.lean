import ProofGen.Conjecture199.Conjecture199GapEx1Tight
import ProofGen.Conjecture199.Conjecture199GapEx1TreeBound

/-!
# WOWII Conjecture 199 — Unconditional Refutation of `(Gap-Ex1)` via `G13`

This module **unconditionally refutes** the over-strong bridge lemma `(Gap-Ex1)`:

> **(Gap-Ex1)** If `G` is 2-connected, `excess(G) ≤ 1`, and non-traceable,
> then `tree(G) ≥ α(G)`.

We exhibit the explicit 13-vertex split graph `G13` on `Fin 13`:
- Independent set `I = {0, 1, 2, 3, 4, 5, 6}` (`|I| = 7`).
- Clique `R = {7, 8, 9, 10, 11, 12}` (`|R| = 6`).
- `0` is adjacent to every vertex of `R`.
- Block 0: `{1, 2}` complete to `{7, 8}`.
- Block 1: `{3, 4}` complete to `{9, 10}`.
- Block 2: `{5, 6}` complete to `{11, 12}`.

We prove unconditionally (zero `sorry`, zero custom axioms, zero `decide` brute force):
1. `G13_connected` and `G13_two_connected` (`κ(G13) ≥ 2`; in fact `G13 - {7, 8}` is disconnected).
2. `G13_excess_le_one`: `∀ T : Finset (Fin 13), c(G13 - T) ≤ |T| + 1`.
3. `G13_I_indep` and `G13_I_card`: `α(G13) ≥ 7`.
4. `G13_tree_le_six`: every induced tree of `G13` has at most `6` vertices (`tree(G13) ≤ 6 < 7 ≤ α(G13)`).
5. `G13_not_traceable`: `G13` has no Hamiltonian path.
6. `gap_ex1_false`: packages all five statements into a single existential refutation.

**Note for Conjecture 199:** `G13` has `κ(G13) = 2` and `tree(G13) = 6`, so
`tree(G13) - 2 = 4 > 2 = κ(G13)`. Thus `G13` does **not** refute Conjecture 199
itself; it refutes only `(Gap-Ex1)` as stated without the `tree - 2 ≤ κ` hypothesis.
-/

namespace ProofGen.Conjecture199.GapEx1Refuted

open ProofGen.Conjecture199.GapEx1Tight
open ProofGen.Conjecture199.GapEx1TreeBound

/-- Block index `0, 1, 2` for a non-universal vertex in `I \ {0}` or in `R`. -/
def blockOf (v : Fin 13) : Nat :=
  if v.val = 1 ∨ v.val = 2 ∨ v.val = 7 ∨ v.val = 8 then 0
  else if v.val = 3 ∨ v.val = 4 ∨ v.val = 9 ∨ v.val = 10 then 1
  else 2

/-- The bipartite adjacency relation between `I` and `R` in `G13`. -/
def crossAdj (i r : Fin 13) : Prop :=
  i.val = 0 ∨ blockOf i = blockOf r

/-- Adjacency relation of the 13-vertex split-graph counterexample `G13`. -/
def adj13 (u v : Fin 13) : Prop :=
  (7 ≤ u.val ∧ 7 ≤ v.val ∧ u ≠ v) ∨
  (u.val < 7 ∧ 7 ≤ v.val ∧ crossAdj u v) ∨
  (v.val < 7 ∧ 7 ≤ u.val ∧ crossAdj v u)

/-- The 13-vertex split-graph counterexample `G13`. -/
def G13 : SimpleGraph (Fin 13) where
  Adj := adj13
  symm := ⟨by
    intro u v h
    rcases h with ⟨hu, hv, hne⟩ | ⟨hu, hv, hc⟩ | ⟨hv, hu, hc⟩
    · exact Or.inl ⟨hv, hu, hne.symm⟩
    · exact Or.inr (Or.inr ⟨hu, hv, hc⟩)
    · exact Or.inr (Or.inl ⟨hv, hu, hc⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, hne⟩ | ⟨hu, hu', _⟩ | ⟨hu, hu', _⟩
    · exact hne rfl
    · omega
    · omega⟩

/-- The independent set `I = {0, 1, 2, 3, 4, 5, 6}` of size `7`. -/
def I13 : Finset (Fin 13) :=
  Finset.univ.filter (fun v : Fin 13 => v.val < 7)

/-- The clique `R = {7, 8, 9, 10, 11, 12}` of size `6`. -/
def R13 : Finset (Fin 13) :=
  Finset.univ.filter (fun v : Fin 13 => 7 ≤ v.val)

lemma mem_I13 {v : Fin 13} : v ∈ I13 ↔ v.val < 7 := by
  simp [I13]

lemma mem_R13 {v : Fin 13} : v ∈ R13 ↔ 7 ≤ v.val := by
  simp [R13]

lemma part_I13_R13 (v : Fin 13) : v ∈ I13 ↔ v ∉ R13 := by
  simp [I13, R13]

lemma card_I13 : I13.card = 7 := by decide
lemma card_R13 : R13.card = 6 := by decide

lemma G13_I13_indep : G13.IsIndepSet (I13 : Set (Fin 13)) := by
  intro u hu v hv _ hadj
  have hu' : u.val < 7 := by simpa [I13] using hu
  have hv' : v.val < 7 := by simpa [I13] using hv
  rcases hadj with ⟨h7, _, _⟩ | ⟨_, h7, _⟩ | ⟨_, h7, _⟩ <;> omega

lemma G13_R13_adj {u v : Fin 13} (hu : 7 ≤ u.val) (hv : 7 ≤ v.val) (hne : u ≠ v) :
    G13.Adj u v :=
  Or.inl ⟨hu, hv, hne⟩

lemma G13_zero_adj_R {r : Fin 13} (hr : 7 ≤ r.val) : G13.Adj ⟨0, by omega⟩ r :=
  Or.inr (Or.inl ⟨by simp, hr, Or.inl rfl⟩)

lemma blockOf_lt_three (v : Fin 13) : blockOf v < 3 := by
  unfold blockOf
  split_ifs <;> omega

lemma adj_I_R_iff {i r : Fin 13} (hi : i.val < 7) (hr : 7 ≤ r.val) :
    G13.Adj i r ↔ i.val = 0 ∨ blockOf i = blockOf r := by
  constructor
  · intro h
    rcases h with ⟨h7, _, _⟩ | ⟨_, _, hc⟩ | ⟨_, h7, _⟩
    · omega
    · exact hc
    · omega
  · intro hc
    exact Or.inr (Or.inl ⟨hi, hr, hc⟩)

/-- Every vertex `i ∈ I13` has at least two neighbors in `R13`. -/
lemma I13_two_nbrs_in_R (i : Fin 13) (hi : i.val < 7) :
    ∃ r₁ r₂ : Fin 13, 7 ≤ r₁.val ∧ 7 ≤ r₂.val ∧ r₁ ≠ r₂ ∧
      G13.Adj i r₁ ∧ G13.Adj i r₂ := by
  have hb := blockOf_lt_three i
  by_cases h0 : blockOf i = 0
  · refine ⟨⟨7, by omega⟩, ⟨8, by omega⟩, by simp, by simp,
      fun h => by have := congrArg Fin.val h; simp at this, ?_, ?_⟩
    · exact (adj_I_R_iff hi (by simp)).mpr (Or.inr (by rw [h0]; rfl))
    · exact (adj_I_R_iff hi (by simp)).mpr (Or.inr (by rw [h0]; rfl))
  · by_cases h1 : blockOf i = 1
    · refine ⟨⟨9, by omega⟩, ⟨10, by omega⟩, by simp, by simp,
        fun h => by have := congrArg Fin.val h; simp at this, ?_, ?_⟩
      · exact (adj_I_R_iff hi (by simp)).mpr (Or.inr (by rw [h1]; rfl))
      · exact (adj_I_R_iff hi (by simp)).mpr (Or.inr (by rw [h1]; rfl))
    · have h2 : blockOf i = 2 := by omega
      refine ⟨⟨11, by omega⟩, ⟨12, by omega⟩, by simp, by simp,
        fun h => by have := congrArg Fin.val h; simp at this, ?_, ?_⟩
      · exact (adj_I_R_iff hi (by simp)).mpr (Or.inr (by rw [h2]; rfl))
      · exact (adj_I_R_iff hi (by simp)).mpr (Or.inr (by rw [h2]; rfl))

/-- `G13` is 2-connected: deleting any single vertex leaves a connected graph. -/
theorem G13_two_connected (v : Fin 13) :
    (G13.induce (({v} : Set (Fin 13))ᶜ)).Connected := by
  let S : Set (Fin 13) := ({v} : Set (Fin 13))ᶜ
  let H := G13.induce S
  have hrstar : ∃ r0 : Fin 13, 7 ≤ r0.val ∧ r0 ≠ v := by
    by_cases hv : v = ⟨7, by omega⟩
    · exact ⟨⟨8, by omega⟩, by simp, by rw [hv]; intro h; have := congrArg Fin.val h; simp at this⟩
    · exact ⟨⟨7, by omega⟩, by simp, fun h => hv h.symm⟩
  obtain ⟨r0, hr0_7, hr0_ne⟩ := hrstar
  let r0' : S := ⟨r0, hr0_ne⟩
  have hneS : Nonempty S := ⟨r0'⟩
  have hto : ∀ x : S, H.Reachable x r0' := by
    intro ⟨x, hx⟩
    by_cases hx7 : 7 ≤ x.val
    · by_cases hxr : x = r0
      · subst hxr; exact SimpleGraph.Reachable.refl r0'
      · exact (show H.Adj ⟨x, hx⟩ r0' from G13_R13_adj hx7 hr0_7 hxr).reachable
    · have hxi : x.val < 7 := by omega
      obtain ⟨r1, r2, hr1_7, hr2_7, hr12, hxr1, hxr2⟩ := I13_two_nbrs_in_R x hxi
      have hr : ∃ r : Fin 13, 7 ≤ r.val ∧ r ≠ v ∧ G13.Adj x r := by
        by_cases h1 : r1 = v
        · exact ⟨r2, hr2_7, fun h2 => hr12 (h1.trans h2.symm), hxr2⟩
        · exact ⟨r1, hr1_7, h1, hxr1⟩
      obtain ⟨r, hr7, hrv, hxr⟩ := hr
      let r' : S := ⟨r, hrv⟩
      have h1 : H.Reachable ⟨x, hx⟩ r' := (show H.Adj ⟨x, hx⟩ r' from hxr).reachable
      have h2 : H.Reachable r' r0' := by
        by_cases hrr : r = r0
        · subst hrr; exact SimpleGraph.Reachable.refl r0'
        · exact (show H.Adj r' r0' from G13_R13_adj hr7 hr0_7 hrr).reachable
      exact h1.trans h2
  exact @SimpleGraph.Connected.mk _ H (fun x y => (hto x).trans (hto y).symm) hneS

/-- `G13` is connected. -/
theorem G13_connected : G13.Connected := by
  let r0 : Fin 13 := ⟨7, by omega⟩
  have hto : ∀ x : Fin 13, G13.Reachable x r0 := by
    intro x
    by_cases hx7 : 7 ≤ x.val
    · by_cases hxr : x = r0
      · subst hxr; exact SimpleGraph.Reachable.refl r0
      · exact (G13_R13_adj hx7 (by decide) hxr).reachable
    · obtain ⟨r1, _, hr1_7, _, _, hxr1, _⟩ := I13_two_nbrs_in_R x (by omega)
      have h1 : G13.Reachable x r1 := hxr1.reachable
      have h2 : G13.Reachable r1 r0 := by
        by_cases hrr : r1 = r0
        · subst hrr; exact SimpleGraph.Reachable.refl r0
        · exact (G13_R13_adj hr1_7 (by decide) hrr).reachable
      exact h1.trans h2
  exact ⟨fun x y => (hto x).trans (hto y).symm⟩

/-- Block `j ∈ {0, 1, 2}` of `R13`. -/
def blockR (j : Nat) : Finset (Fin 13) :=
  R13.filter (fun r => blockOf r = j)

/-- Block `j ∈ {0, 1, 2}` of `I13 \ {0}`. -/
def blockA (j : Nat) : Finset (Fin 13) :=
  I13.filter (fun i => i.val ≠ 0 ∧ blockOf i = j)

lemma card_blockR : ∀ j : Nat, j < 3 → (blockR j).card = 2
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, h => by omega

lemma card_blockA : ∀ j : Nat, j < 3 → (blockA j).card = 2
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, h => by omega

/-- `G13` has excess at most `1`: for every `T : Finset (Fin 13)`,
the number of connected components of `G13 - T` is at most `T.card + 1`. -/
theorem G13_excess_le_one : ExcessLe G13 1 := by
  classical
  intro T
  let H := DelSub G13 T
  by_cases hR : (R13 \ T).Nonempty
  · -- Case 1: some `r* ∈ R13 \ T` survives. All of `R13 \ T` lies in `r*`'s component.
    obtain ⟨rstar, hrstar_mem⟩ := hR
    have hrstar_R : 7 ≤ rstar.val := mem_R13.mp (Finset.mem_sdiff.mp hrstar_mem).1
    have hrstar_notT : rstar ∉ T := (Finset.mem_sdiff.mp hrstar_mem).2
    let cstar : H.ConnectedComponent := H.connectedComponentMk ⟨rstar, hrstar_notT⟩
    -- Let `iso` be the vertices in `I13 \ T` whose `R`-block is completely contained in `T`.
    let iso : Finset (Fin 13) :=
      (I13 \ T).filter (fun i => i.val ≠ 0 ∧ blockR (blockOf i) ⊆ T)
    -- Every component of `H` is either `cstar` or the component of some `i ∈ iso`!
    have hcomp_surj : ∀ c : H.ConnectedComponent,
        c = cstar ∨ ∃ i ∈ iso, ∃ hi : i ∉ T, c = H.connectedComponentMk ⟨i, hi⟩ := by
      refine SimpleGraph.ConnectedComponent.ind (fun ⟨x, hx⟩ => ?_)
      by_cases hx7 : 7 ≤ x.val
      · left
        have heq_or_adj : x = rstar ∨ G13.Adj x rstar :=
          if h : x = rstar then Or.inl h else Or.inr (G13_R13_adj hx7 hrstar_R h)
        rcases heq_or_adj with rfl | hadj
        · rfl
        · rw [SimpleGraph.ConnectedComponent.eq]
          exact (show H.Adj ⟨x, hx⟩ ⟨rstar, hrstar_notT⟩ from hadj).reachable
      · have hxi : x.val < 7 := by omega
        by_cases hx0 : x.val = 0
        · left
          rw [SimpleGraph.ConnectedComponent.eq]
          exact (show H.Adj ⟨x, hx⟩ ⟨rstar, hrstar_notT⟩ from
            (adj_I_R_iff hxi hrstar_R).mpr (Or.inl hx0)).reachable
        · by_cases hsub : blockR (blockOf x) ⊆ T
          · right
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_I13.mpr hxi, hx⟩, hx0, hsub⟩, hx, rfl⟩
          · left
            obtain ⟨r, hr_blk, hr_notT⟩ := Finset.not_subset.mp hsub
            have hr_R : 7 ≤ r.val := mem_R13.mp (Finset.mem_filter.mp hr_blk).1
            have hr_b : blockOf r = blockOf x := (Finset.mem_filter.mp hr_blk).2
            have h1 : H.Reachable ⟨x, hx⟩ ⟨r, hr_notT⟩ :=
              (show H.Adj ⟨x, hx⟩ ⟨r, hr_notT⟩ from
                (adj_I_R_iff hxi hr_R).mpr (Or.inr hr_b.symm)).reachable
            have h2 : H.Reachable ⟨r, hr_notT⟩ ⟨rstar, hrstar_notT⟩ := by
              by_cases hrr : r = rstar
              · subst hrr; exact SimpleGraph.Reachable.refl _
              · exact (show H.Adj ⟨r, hr_notT⟩ ⟨rstar, hrstar_notT⟩ from
                  G13_R13_adj hr_R hrstar_R hrr).reachable
            rw [SimpleGraph.ConnectedComponent.eq]
            exact h1.trans h2
    -- Map `Option {i // i ∈ iso}` onto `H.ConnectedComponent`!
    let g : Option {i : Fin 13 // i ∈ iso} → H.ConnectedComponent := fun
      | none => cstar
      | some ⟨i, hi⟩ => H.connectedComponentMk ⟨i, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2⟩
    have hg_surj : Function.Surjective g := by
      intro c
      rcases hcomp_surj c with rfl | ⟨i, hi, _, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨i, hi⟩, rfl⟩
    have hcomp_le : Nat.card (DelSub G13 T).ConnectedComponent ≤ iso.card + 1 := by
      have h1 : Nat.card H.ConnectedComponent ≤ Nat.card (Option {i : Fin 13 // i ∈ iso}) :=
        Nat.card_le_card_of_surjective g hg_surj
      have h2 : Nat.card (Option {i : Fin 13 // i ∈ iso}) = iso.card + 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
      exact le_trans h1 h2.le
    -- Show `iso.card ≤ T.card`: each full block `j` with `blockR j ⊆ T` contributes 2 to `T` and at most 2 to `iso`!
    let fullBlocks : Finset (Fin 3) := Finset.univ.filter (fun j => blockR j.val ⊆ T)
    have hiso_le : iso.card ≤ 2 * fullBlocks.card := by
      have hsub : iso ⊆ fullBlocks.biUnion (fun j => blockA j.val) := by
        intro i hi
        have hiI := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1
        have hi0 := (Finset.mem_filter.mp hi).2.1
        have hsub_i := (Finset.mem_filter.mp hi).2.2
        refine Finset.mem_biUnion.mpr ⟨⟨blockOf i, blockOf_lt_three i⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_i⟩
        · exact Finset.mem_filter.mpr ⟨hiI, hi0, rfl⟩
      calc iso.card
          ≤ (fullBlocks.biUnion (fun j => blockA j.val)).card := Finset.card_le_card hsub
        _ ≤ ∑ j ∈ fullBlocks, (blockA j.val).card := Finset.card_biUnion_le
        _ = ∑ _j ∈ fullBlocks, 2 := by
            refine Finset.sum_congr rfl (fun j _ => card_blockA j.val j.isLt)
        _ = 2 * fullBlocks.card := by simp [Nat.mul_comm]
    have hT_ge : 2 * fullBlocks.card ≤ T.card := by
      have hsub : fullBlocks.biUnion (fun j => blockR j.val) ⊆ T := by
        intro r hr
        obtain ⟨j, hj, hrj⟩ := Finset.mem_biUnion.mp hr
        exact (Finset.mem_filter.mp hj).2 hrj
      have hdisj : Set.PairwiseDisjoint (fullBlocks : Set (Fin 3)) (fun j => blockR j.val) := by
        intro j1 _ j2 _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        have h1 := (Finset.mem_filter.mp hr1).2
        have h2 := (Finset.mem_filter.mp hr2).2
        exact hne (Fin.ext (h1.symm.trans h2))
      have hcard_eq : (fullBlocks.biUnion (fun j => blockR j.val)).card = 2 * fullBlocks.card := by
        rw [Finset.card_biUnion hdisj]
        calc ∑ j ∈ fullBlocks, (blockR j.val).card
            = ∑ _j ∈ fullBlocks, 2 := Finset.sum_congr rfl (fun j _ => card_blockR j.val j.isLt)
          _ = 2 * fullBlocks.card := by simp [Nat.mul_comm]
      rw [← hcard_eq]
      exact Finset.card_le_card hsub
    omega
  · -- Case 2: `R13 ⊆ T`, so `T.card ≥ 6` and at most `7` vertices survive in `I13`.
    have hRsub : R13 ⊆ T := by
      intro r hr
      by_contra hnotT
      exact hR ⟨r, Finset.mem_sdiff.mpr ⟨hr, hnotT⟩⟩
    have hTge : 6 ≤ T.card := by
      have := Finset.card_le_card hRsub
      rwa [card_R13] at this
    have hcomp_le : Nat.card (DelSub G13 T).ConnectedComponent ≤ Nat.card (↑((T : Set (Fin 13))ᶜ)) := by
      exact Nat.card_le_card_of_surjective H.connectedComponentMk (fun c =>
        SimpleGraph.ConnectedComponent.ind (fun x => ⟨x, rfl⟩) c)
    have hcompl_card : Nat.card (↑((T : Set (Fin 13))ᶜ)) = 13 - T.card := by
      have h1 : Nat.card (↑((T : Set (Fin 13))ᶜ)) = (Finset.univ \ T).card := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        refine Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by simp))
      rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega

/-- Helper: any 3 pairwise-distinct mutually adjacent vertices form a cycle of length 3. -/
lemma triangle_isCycle {V : Type*} {H : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c a) :
    (SimpleGraph.Walk.cons h1
      (SimpleGraph.Walk.cons h2
        (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).IsCycle := by
  let cyc := SimpleGraph.Walk.cons h1
    (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))
  have hnd_e : cyc.edges.Nodup := by
    simp only [cyc, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨?_, ?_⟩, ⟨?_, by simp⟩⟩
    · intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h', _⟩ | ⟨h', _⟩
      · exact hab h'
      · exact hac h'
    · intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact hac h'
      · exact hbc h'
    · intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h', _⟩ | ⟨h', _⟩
      · exact hbc h'
      · exact hab h'.symm
  have hnd_s : cyc.support.tail.Nodup := by
    simp only [cyc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨hbc, hab.symm⟩, ⟨hac.symm, by simp⟩⟩
  exact ⟨⟨⟨hnd_e⟩, by simp⟩, hnd_s⟩

/-- Any subset of `R13` of size `3` contains a triangle, so an induced tree meets
`R13` in at most `2` vertices. -/
lemma tree_inter_R_le_two {S : Finset (Fin 13)} (htree : IsInducedTree G13 S) :
    (S ∩ R13).card ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ (S ∩ R13).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge3
  rw [Finset.card_eq_three] at hTcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hTcard
  have haS : a ∈ S := (Finset.mem_inter.mp (hTsub (by simp))).1
  have hbS : b ∈ S := (Finset.mem_inter.mp (hTsub (by simp))).1
  have hcS : c ∈ S := (Finset.mem_inter.mp (hTsub (by simp))).1
  have haR : 7 ≤ a.val := mem_R13.mp (Finset.mem_inter.mp (hTsub (by simp))).2
  have hbR : 7 ≤ b.val := mem_R13.mp (Finset.mem_inter.mp (hTsub (by simp))).2
  have hcR : 7 ≤ c.val := mem_R13.mp (Finset.mem_inter.mp (hTsub (by simp))).2
  let H := G13.induce (S : Set (Fin 13))
  let a' : (S : Set (Fin 13)) := ⟨a, haS⟩
  let b' : (S : Set (Fin 13)) := ⟨b, hbS⟩
  let c' : (S : Set (Fin 13)) := ⟨c, hcS⟩
  have h1 : H.Adj a' b' := G13_R13_adj haR hbR hab
  have h2 : H.Adj b' c' := G13_R13_adj hbR hcR hbc
  have h3 : H.Adj c' a' := G13_R13_adj hcR haR hac.symm
  exact htree.2 _ (triangle_isCycle
    (fun h => hab (congrArg Subtype.val h))
    (fun h => hac (congrArg Subtype.val h))
    (fun h => hbc (congrArg Subtype.val h))
    h1 h2 h3)

/-- Every induced tree in `G13` has at most `6` vertices (`tree(G13) ≤ 6`). -/
theorem G13_tree_le_six : TreeLe G13 6 := by
  intro S htree
  have hpart : S = (S ∩ I13) ∪ (S ∩ R13) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      by_cases h : x.val < 7
      · exact Or.inl ⟨hx, mem_I13.mpr h⟩
      · exact Or.inr ⟨hx, mem_R13.mpr (by omega)⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint (S ∩ I13) (S ∩ R13) := by
    rw [Finset.disjoint_left]
    intro x hxI hxR
    have h1 := mem_I13.mp (Finset.mem_inter.mp hxI).2
    have h2 := mem_R13.mp (Finset.mem_inter.mp hxR).2
    omega
  have hcardS : S.card = (S ∩ I13).card + (S ∩ R13).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_union_of_disjoint hdisj
  have hR_le : (S ∩ R13).card ≤ 2 := tree_inter_R_le_two htree
  by_cases hR0 : (S ∩ R13).card = 0
  · -- `S ⊆ I13` is independent and connected ⇒ `|S| ≤ 1`.
    have hSI_le : (S ∩ I13).card ≤ 1 := by
      by_contra hgt
      have hge2 : 1 < (S ∩ I13).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hge2
      have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
      have hyS : y ∈ S := (Finset.mem_inter.mp hy).1
      obtain ⟨p⟩ := htree.1.preconnected ⟨x, hxS⟩ ⟨y, hyS⟩
      cases p with
      | nil => exact hxy rfl
      | @cons _ z _ hadj _ =>
        have hzR : z.val ∉ R13 := fun hzR => by
          have : 0 < (S ∩ R13).card := Finset.card_pos.mpr ⟨z.val, Finset.mem_inter.mpr ⟨z.property, hzR⟩⟩
          omega
        have hzI : z.val ∈ I13 := (part_I13_R13 z.val).mpr hzR
        have hxI : x ∈ I13 := (Finset.mem_inter.mp hx).2
        exact G13_I13_indep hxI hzI (G13.ne_of_adj hadj) hadj
    omega
  · by_cases hR1 : (S ∩ R13).card = 1
    · -- `S ∩ R13 = {r}` ⇒ every `i ∈ S ∩ I13` is adjacent to `r` (at most `3` such vertices!).
      obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hR1
      have hrS : r ∈ S := (Finset.mem_inter.mp (hr_eq ▸ Finset.mem_singleton_self r)).1
      have hrR : 7 ≤ r.val := mem_R13.mp (Finset.mem_inter.mp (hr_eq ▸ Finset.mem_singleton_self r)).2
      have hsub : S ∩ I13 ⊆ insert ⟨0, by omega⟩ (blockA (blockOf r)) := by
        intro i hi
        have hiS : i ∈ S := (Finset.mem_inter.mp hi).1
        have hiI : i ∈ I13 := (Finset.mem_inter.mp hi).2
        obtain ⟨p⟩ := htree.1.preconnected ⟨i, hiS⟩ ⟨r, hrS⟩
        cases p with
        | nil =>
          have := mem_I13.mp hiI
          omega
        | @cons _ z _ hadj _ =>
          have hzR : z.val ∈ R13 := by
            by_contra hnotR
            have hzI := (part_I13_R13 z.val).mpr hnotR
            exact G13_I13_indep hiI hzI (G13.ne_of_adj hadj) hadj
          have hz_eq_r : z.val = r := by
            have hz_mem : z.val ∈ S ∩ R13 := Finset.mem_inter.mpr ⟨z.property, hzR⟩
            rw [hr_eq, Finset.mem_singleton] at hz_mem
            exact hz_mem
          have hir : G13.Adj i r := hz_eq_r ▸ hadj
          rcases (adj_I_R_iff (mem_I13.mp hiI) hrR).mp hir with h0 | hb
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
          · by_cases hi0 : i.val = 0
            · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hi0))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hiI, hi0, hb⟩))
      have hSI_le : (S ∩ I13).card ≤ 3 := by
        calc (S ∩ I13).card
            ≤ (insert ⟨0, by omega⟩ (blockA (blockOf r))).card := Finset.card_le_card hsub
          _ ≤ (blockA (blockOf r)).card + 1 := Finset.card_insert_le _ _
          _ = 3 := by rw [card_blockA (blockOf r) (blockOf_lt_three r)]
      omega
    · -- `S ∩ R13 = {r₁, r₂}`: `0 ∉ S` (else triangle `{0, r₁, r₂}`), so `S ∩ I13 ⊆ blockA (blockOf r₁) ∪ blockA (blockOf r₂)`.
      have hR2 : (S ∩ R13).card = 2 := by omega
      obtain ⟨r1, r2, hr12, hReq⟩ := Finset.card_eq_two.mp hR2
      have hr1_mem : r1 ∈ S ∩ R13 := by rw [hReq]; simp
      have hr2_mem : r2 ∈ S ∩ R13 := by rw [hReq]; simp
      have hr1S : r1 ∈ S := (Finset.mem_inter.mp hr1_mem).1
      have hr2S : r2 ∈ S := (Finset.mem_inter.mp hr2_mem).1
      have hr1R : 7 ≤ r1.val := mem_R13.mp (Finset.mem_inter.mp hr1_mem).2
      have hr2R : 7 ≤ r2.val := mem_R13.mp (Finset.mem_inter.mp hr2_mem).2
      -- `0 ∉ S`, else `{0, r1, r2}` induces a triangle!
      have h0_notS : (⟨0, by omega⟩ : Fin 13) ∉ S := by
        intro h0S
        let H := G13.induce (S : Set (Fin 13))
        let z0 : (S : Set (Fin 13)) := ⟨⟨0, by omega⟩, h0S⟩
        let x1 : (S : Set (Fin 13)) := ⟨r1, hr1S⟩
        let x2 : (S : Set (Fin 13)) := ⟨r2, hr2S⟩
        have h1 : H.Adj z0 x1 := G13_zero_adj_R hr1R
        have h2 : H.Adj x1 x2 := G13_R13_adj hr1R hr2R hr12
        have h3 : H.Adj x2 z0 := (G13_zero_adj_R hr2R).symm
        have h0r1 : (⟨0, by omega⟩ : Fin 13) ≠ r1 := fun h => by
          have hv : (0 : Nat) = r1.val := congrArg Fin.val h; omega
        have h0r2 : (⟨0, by omega⟩ : Fin 13) ≠ r2 := fun h => by
          have hv : (0 : Nat) = r2.val := congrArg Fin.val h; omega
        exact htree.2 _ (triangle_isCycle
          (fun h => h0r1 (congrArg Subtype.val h))
          (fun h => h0r2 (congrArg Subtype.val h))
          (fun h => hr12 (congrArg Subtype.val h))
          h1 h2 h3)
      have hsub : S ∩ I13 ⊆ blockA (blockOf r1) ∪ blockA (blockOf r2) := by
        intro i hi
        have hiS : i ∈ S := (Finset.mem_inter.mp hi).1
        have hiI : i ∈ I13 := (Finset.mem_inter.mp hi).2
        have hi0 : i.val ≠ 0 := fun h0 => h0_notS (by
          have : i = ⟨0, by omega⟩ := Fin.ext h0
          exact this ▸ hiS)
        obtain ⟨p⟩ := htree.1.preconnected ⟨i, hiS⟩ ⟨r1, hr1S⟩
        cases p with
        | nil =>
          have := mem_I13.mp hiI
          omega
        | @cons _ z _ hadj _ =>
          have hzR : z.val ∈ R13 := by
            by_contra hnotR
            have hzI := (part_I13_R13 z.val).mpr hnotR
            exact G13_I13_indep hiI hzI (G13.ne_of_adj hadj) hadj
          have hz_mem : z.val ∈ S ∩ R13 := Finset.mem_inter.mpr ⟨z.property, hzR⟩
          rw [hReq, Finset.mem_insert, Finset.mem_singleton] at hz_mem
          rcases hz_mem with hzr1 | hzr2
          · have hb := ((adj_I_R_iff (mem_I13.mp hiI) hr1R).mp (hzr1 ▸ hadj)).resolve_left hi0
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, hi0, hb⟩)
          · have hb := ((adj_I_R_iff (mem_I13.mp hiI) hr2R).mp (hzr2 ▸ hadj)).resolve_left hi0
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiI, hi0, hb⟩)
      have hSI_le : (S ∩ I13).card ≤ 4 := by
        calc (S ∩ I13).card
            ≤ (blockA (blockOf r1) ∪ blockA (blockOf r2)).card := Finset.card_le_card hsub
          _ ≤ (blockA (blockOf r1)).card + (blockA (blockOf r2)).card := Finset.card_union_le _ _
          _ = 4 := by
              rw [card_blockA (blockOf r1) (blockOf_lt_three r1),
                  card_blockA (blockOf r2) (blockOf_lt_three r2)]
      omega

/-- Helper: in any chain of alternating vertices of `G13` that does NOT contain `0`,
every vertex in the chain has the same `blockOf` value. -/
lemma same_block_of_alt_chain_no_zero :
    ∀ L : List (Fin 13),
      L.IsChain G13.Adj →
      L.IsChain (fun a b => (a ∈ I13) ≠ (b ∈ I13)) →
      (⟨0, by omega⟩ : Fin 13) ∉ L →
      ∀ x ∈ L, ∀ y ∈ L, blockOf x = blockOf y
  | [], _, _, _, _, hx, _, _ => by simp at hx
  | [a], _, _, _, x, hx, y, hy => by
    simp only [List.mem_singleton] at hx hy
    rw [hx, hy]
  | a :: b :: rest, hch, halt, hno0, x, hx, y, hy => by
    rw [List.isChain_cons_cons] at hch halt
    have ha0 : a.val ≠ 0 := fun h => hno0 (by
      have ha_eq : a = ⟨0, by omega⟩ := Fin.ext h
      exact ha_eq ▸ List.mem_cons_self)
    have hb0 : b.val ≠ 0 := fun h => hno0 (by
      have hb_eq : b = ⟨0, by omega⟩ := Fin.ext h
      exact List.mem_cons_of_mem a (hb_eq ▸ List.mem_cons_self))
    have hno0' : (⟨0, by omega⟩ : Fin 13) ∉ b :: rest := fun h => hno0 (List.mem_cons_of_mem a h)
    have hab_blk : blockOf a = blockOf b := by
      by_cases haI : a ∈ I13
      · have hbR : b ∈ R13 := by
          by_contra hnotR
          exact halt.1 (by simp [haI, (part_I13_R13 b).mpr hnotR])
        exact ((adj_I_R_iff (mem_I13.mp haI) (mem_R13.mp hbR)).mp hch.1).resolve_left ha0
      · have hbI : b ∈ I13 := by
          by_contra hnotI
          exact halt.1 (by simp [haI, hnotI])
        have haR : a ∈ R13 := by
          by_contra hnotR
          exact haI ((part_I13_R13 a).mpr hnotR)
        exact (((adj_I_R_iff (mem_I13.mp hbI) (mem_R13.mp haR)).mp hch.1.symm).resolve_left hb0).symm
    have ih := same_block_of_alt_chain_no_zero (b :: rest) hch.2 halt.2 hno0'
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact hab_blk.trans (ih b (by simp) y hy')
    · exact (ih x hx' b (by simp)).trans hab_blk.symm
    · exact ih x hx' y hy'

/-- Splitting a list around an element `z`: every element is in the left part, equal to `z`, or in the right part. -/
lemma split_at_mem {α : Type*} (z : α) :
    ∀ L : List α, L.Nodup → z ∈ L →
      ∃ L₁ L₂ : List α, L = L₁ ++ z :: L₂ ∧ z ∉ L₁ ∧ z ∉ L₂
  | [], _, hz => by simp at hz
  | a :: rest, hnd, hz => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨[], rest, rfl, by simp, hnd.1⟩
    · obtain ⟨L₁, L₂, heq, h1, h2⟩ := split_at_mem z rest hnd.2 hz'
      refine ⟨a :: L₁, L₂, by simp [heq], ?_, h2⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hnd.1 (h ▸ hz'), h1⟩

/-- Helper: `IsChain` is preserved on the left and right pieces of `L₁ ++ z :: L₂`. -/
lemma isChain_append_left {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α}
    (h : (L₁ ++ L₂).IsChain R) : L₁.IsChain R := by
  exact h.left_of_append

lemma isChain_append_right {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α}
    (h : (L₁ ++ L₂).IsChain R) : L₂.IsChain R := by
  exact h.right_of_append

/-- **`G13` is NOT traceable:** it has no Hamiltonian path! -/
theorem G13_not_traceable : ¬ ∃ L : List (Fin 13), IsHamPathList G13 L := by
  rw [tight_traceable_iff_alt_ham_path part_I13_R13 G13_I13_indep (by rw [card_I13, card_R13])]
  rintro ⟨L, ⟨⟨hnodup, hchain⟩, hspan⟩, halt⟩
  let z0 : Fin 13 := ⟨0, by omega⟩
  obtain ⟨L₁, L₂, hsplit, hno1, hno2⟩ := split_at_mem z0 L hnodup (hspan z0)
  rw [hsplit] at hchain halt
  have hch1 : L₁.IsChain G13.Adj := isChain_append_left hchain
  have hch2 : L₂.IsChain G13.Adj := isChain_append_left (L₁ := L₂) (L₂ := []) (by
    simpa using (isChain_append_right hchain).tail)
  have halt1 : L₁.IsChain (fun a b => (a ∈ I13) ≠ (b ∈ I13)) := isChain_append_left halt
  have halt2 : L₂.IsChain (fun a b => (a ∈ I13) ≠ (b ∈ I13)) := by
    have ht := isChain_append_right halt
    exact ht.tail
  -- Three representatives in distinct blocks (1 in block 0, 3 in block 1, 5 in block 2).
  let v0 : Fin 13 := ⟨1, by omega⟩
  let v1 : Fin 13 := ⟨3, by omega⟩
  let v2 : Fin 13 := ⟨5, by omega⟩
  have hmem_split : ∀ v : Fin 13, v ≠ z0 → v ∈ L₁ ∨ v ∈ L₂ := by
    intro v hv
    have hm : v ∈ L₁ ++ z0 :: L₂ := hsplit ▸ hspan v
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with h1 | rfl | h2
    · exact Or.inl h1
    · exact absurd rfl hv
    · exact Or.inr h2
  have hv0 := hmem_split v0 (by decide)
  have hv1 := hmem_split v1 (by decide)
  have hv2 := hmem_split v2 (by decide)
  have hneq01 : blockOf v0 ≠ blockOf v1 := by decide
  have hneq02 : blockOf v0 ≠ blockOf v2 := by decide
  have hneq12 : blockOf v1 ≠ blockOf v2 := by decide
  have hs1 := same_block_of_alt_chain_no_zero L₁ hch1 halt1 hno1
  have hs2 := same_block_of_alt_chain_no_zero L₂ hch2 halt2 hno2
  rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
  · exact hneq01 (hs1 v0 h0 v1 h1)
  · exact hneq01 (hs1 v0 h0 v1 h1)
  · exact hneq02 (hs1 v0 h0 v2 h2)
  · exact hneq12 (hs2 v1 h1 v2 h2)
  · exact hneq12 (hs1 v1 h1 v2 h2)
  · exact hneq02 (hs2 v0 h0 v2 h2)
  · exact hneq01 (hs2 v0 h0 v1 h1)
  · exact hneq01 (hs2 v0 h0 v1 h1)

/-- **Unconditional Refutation of `(Gap-Ex1)`:**
There exists a 13-vertex 2-connected graph `G` with `excess(G) ≤ 1`,
`tree(G) ≤ 6 < 7 ≤ α(G)`, and **no Hamiltonian path**. -/
theorem gap_ex1_false :
    ∃ (G : SimpleGraph (Fin 13)),
      G.Connected ∧
      (∀ v : Fin 13, (G.induce ({v} : Set (Fin 13))ᶜ).Connected) ∧
      ExcessLe G 1 ∧
      TreeLe G 6 ∧
      (∃ I : Finset (Fin 13), G.IsIndepSet (I : Set (Fin 13)) ∧ I.card = 7) ∧
      ¬ (∃ L : List (Fin 13), IsHamPathList G L) :=
  ⟨G13, G13_connected, G13_two_connected, G13_excess_le_one, G13_tree_le_six,
   ⟨I13, G13_I13_indep, card_I13⟩, G13_not_traceable⟩

end ProofGen.Conjecture199.GapEx1Refuted
