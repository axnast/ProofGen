module

public import ProofGen.Conjecture199.Conjecture199MinCutSplit
public import ProofGen.Conjecture199.Conjecture199Toughness

/-!
# Conjecture 199: wall reductions

Reductions collected from the W5/W6/W7 route documents:

1. non-minimum-cut separators up to `2κ - 1` (`conjecture199_of_non_tough_small_sep`);
2. extraction of a minimum cut in a non-complete graph;
3. the open-regime reduction `(R)`;
4. the `tree ≤ α` wall;
5. domination by an edge (`domK2`);
6. simplicial-vertex connectivity monotonicity;
7. true twins;
8. the `Lemma S (r = 3)` / `Lemma A = ∅` block analysis.

Nothing here uses `sorry`, custom axioms, `native_decide` or `unsafe`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

open SimpleGraph ProofGen.Conjecture84
open ProofGen.Conjecture199.Toughness
open scoped symmDiff

namespace ProofGen.Conjecture199

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Minimum cut extraction -/

/-- In a connected non-complete graph there is a minimum vertex cut whose deletion is
disconnected (i.e. the `|S| = n - 1` branch of the definition is not the only minimizer). -/
theorem exists_minCut_of_not_complete (G : SimpleGraph α) (hconn : G.Connected)
    (hnot : ∃ u v : α, u ≠ v ∧ ¬ G.Adj u v) :
    ∃ S : Finset α, S.card = vertexConnectivity G ∧
      ¬ (G.induce ((S : Set α)ᶜ)).Connected := by
  classical
  obtain ⟨u, v, huv, hnuv⟩ := hnot
  let K : Set ℕ := {k : ℕ | ∃ S : Finset α, S.card = k ∧
    (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)}
  have hne : K.Nonempty := by
    obtain ⟨x⟩ := hconn.nonempty
    exact ⟨_, Finset.univ.erase x, rfl,
      Or.inr (by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ])⟩
  have hmem : vertexConnectivity G ∈ K := by
    unfold vertexConnectivity
    rw [ite_eq_left hconn]
    exact Nat.sInf_mem hne
  obtain ⟨S, hScard, hsep | hcard⟩ := hmem
  · exact ⟨S, hScard, hsep⟩
  · exfalso
    have h2 : ({u, v} : Finset α).card = 2 := by
      rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; exact huv),
        Finset.card_singleton]
    have hTcard : (Finset.univ \ {u, v}).card = Fintype.card α - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h2]
    have hTsep : ¬ (G.induce (((Finset.univ \ {u, v}) : Finset α) : Set α)ᶜ).Connected := by
      have hset : (((Finset.univ \ {u, v}) : Finset α) : Set α)ᶜ = ({u, v} : Set α) := by
        rw [Finset.coe_sdiff, Finset.coe_univ, Finset.coe_insert, Finset.coe_singleton]
        ext x
        simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ, true_and,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hset]
      intro hc
      have hu : u ∈ ({u, v} : Set α) := by simp
      have hv : v ∈ ({u, v} : Set α) := by simp
      obtain ⟨p⟩ := hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩
      have hne' : (⟨u, hu⟩ : ↥({u, v} : Set α)) ≠ ⟨v, hv⟩ := fun h => huv (Subtype.ext_iff.mp h)
      have hpos : 0 < p.length := by
        rw [Nat.pos_iff_ne_zero]
        intro h0
        exact hne' (Walk.eq_of_length_eq_zero h0)
      have hadj : G.Adj u ↑(p.getVert 1) := by
        have h := p.adj_getVert_succ hpos
        rwa [Walk.getVert_zero] at h
      have h1 : (↑(p.getVert 1) : α) = u ∨ (↑(p.getVert 1) : α) = v := by
        have hmem := (p.getVert 1).2
        rwa [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases h1 with h1 | h1
      · exact (h1 ▸ hadj).ne rfl
      · exact hnuv (h1 ▸ hadj)
    have hle := vertexConnectivity_le_card_of_separator hconn hTsep
    have hcard2 : 2 ≤ Fintype.card α := by
      have := Finset.card_le_univ ({u, v} : Finset α)
      omega
    omega

/-! ## Independent induced subgraphs are disconnected -/

/-- An independent set with at least two vertices induces a disconnected subgraph. -/
lemma not_connected_induce_of_indep {G : SimpleGraph α} {S : Finset α}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y) (h2 : 2 ≤ S.card) :
    ¬ (G.induce (S : Set α)).Connected := by
  classical
  rintro hc
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨p⟩ := hc.preconnected ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩
  have hne : (⟨x, by simpa using hx⟩ : ↥(S : Set α)) ≠ ⟨y, by simpa using hy⟩ :=
    fun h => hxy (Subtype.ext_iff.mp h)
  have hpos : 0 < p.length := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hne (Walk.eq_of_length_eq_zero h0)
  have hadj : G.Adj x ↑(p.getVert 1) := by
    have h := p.adj_getVert_succ hpos
    rwa [Walk.getVert_zero] at h
  exact hS x hx _ (p.getVert 1).2 hadj.ne hadj

/-- In a split graph, `κ(G)` is at most the degree of every vertex of the independent set.
(A copy of the private helper of `Conjecture199MinCutSplit.lean`, stated through the
public separator bounds.) -/
private lemma vertexConnectivity_le_card_filter_adj (G : SimpleGraph α) (hconn : G.Connected)
    [DecidableRel G.Adj] (K I : Finset α) (hdisj : Disjoint K I)
    (hunion : K ∪ I = Finset.univ)
    (hIindep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj i j) :
    ∀ i ∈ I, vertexConnectivity G ≤ (K.filter (fun x => G.Adj x i)).card := by
  classical
  have hIK' : ∀ x, x ∈ I → x ∉ K := fun x hx => Finset.disjoint_right.mp hdisj hx
  intro i hi
  set N := K.filter (fun x => G.Adj x i) with hN
  have hiN : i ∉ N := by
    simp only [hN, Finset.mem_filter]
    rintro ⟨hK, -⟩
    exact hIK' i hi hK
  by_cases h : (Nᶜ : Finset α) = {i}
  · have hcard : (Nᶜ : Finset α).card = 1 := by rw [h]; simp
    rw [Finset.card_compl] at hcard
    have hle : N.card ≤ Fintype.card α := Finset.card_le_univ N
    exact vertexConnectivity_le_card_of_card_eq hconn (S := N) (by omega)
  · have hsep : ¬ (G.induce ((N : Set α)ᶜ)).Connected := by
      have hiNc : i ∈ (Nᶜ : Finset α) := Finset.mem_compl.mpr hiN
      have hex : ∃ j ∈ (Nᶜ : Finset α), j ≠ i := by
        by_contra h'
        push Not at h'
        exact h (Finset.eq_singleton_iff_unique_mem.mpr ⟨hiNc, fun j hj => h' j hj⟩)
      obtain ⟨j, hj, hji⟩ := hex
      intro hconnH
      let vi : ↥((N : Set α)ᶜ) := ⟨i, by simpa using hiNc⟩
      let vj : ↥((N : Set α)ᶜ) := ⟨j, by simpa using hj⟩
      have hiIsolated : ∀ w : ↥((N : Set α)ᶜ), ¬ (G.induce ((N : Set α)ᶜ)).Adj vi w := by
        intro w hw
        have hadj : G.Adj i w.1 := hw
        have hwN : w.1 ∈ N := by
          by_contra hw'
          rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ w.1) with hK | hI
          · exact hw' (by simp only [hN, Finset.mem_filter]; exact ⟨hK, hadj.symm⟩)
          · exact hIindep i hi w.1 hI (fun hiu => hadj.ne hiu) hadj
        have hwNc : w.1 ∉ N := w.2
        exact hwNc hwN
      have hwalk_eq : ∀ {a b : ↥((N : Set α)ᶜ)},
          (∀ w, ¬ (G.induce ((N : Set α)ᶜ)).Adj a w) →
          (G.induce ((N : Set α)ᶜ)).Walk a b → a = b := by
        intro a b ha q
        induction q with
        | nil => rfl
        | cons hh _ _ => exact absurd hh (ha _)
      obtain ⟨q⟩ := hconnH vi vj
      have heqj : vi = vj := hwalk_eq hiIsolated q
      exact hji (congrArg Subtype.val heqj).symm
    exact vertexConnectivity_le_card_of_separator hconn hsep

/-! ## Relaxed split counting -/

section QuasiCounting

open scoped symmDiff

variable {β : Type*} [DecidableEq β]

/-- Double counting of the incidence sum: `Σ_x |D x| = Σ_i r i`. -/
private lemma qs_sum_degrees_eq (A B : Finset β) (R : β → β → Prop) [DecidableRel R] :
    ∑ x ∈ A, (B.filter (R x)).card = ∑ i ∈ B, (A.filter (fun x => R x i)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- A difference of two `R`-neighbourhoods as a filter. -/
private lemma qs_sdiff_filter (B : Finset β) (R : β → β → Prop) [DecidableRel R] (x y : β) :
    B.filter (R x) \ B.filter (R y) = B.filter (fun i => R x i ∧ ¬ R y i) := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_filter]
  tauto

/-- Double counting: `Σ_{x,y} |D x \ D y| = Σ_i r i * (m - r i)`. -/
private lemma qs_sum_sdiff_card (A B : Finset β) (R : β → β → Prop) [DecidableRel R] :
    ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R x)) \ (B.filter (R y))).card
      = ∑ i ∈ B, (A.filter (fun x => R x i)).card *
          (A.card - (A.filter (fun x => R x i)).card) := by
  have h1 : ∀ x y, ((B.filter (R x)) \ (B.filter (R y))).card
      = ∑ i ∈ B, (if R x i then 1 else 0) * (if R y i then 0 else 1) := by
    intro x y
    rw [qs_sdiff_filter, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : R x i <;> by_cases hy : R y i <;> simp [hx, hy]
  simp_rw [h1]
  have hinner : ∀ x, ∑ y ∈ A, ∑ i ∈ B, (if R x i then 1 else 0) * (if R y i then 0 else 1)
      = ∑ i ∈ B, ∑ y ∈ A, (if R x i then 1 else 0) * (if R y i then 0 else 1) :=
    fun x => Finset.sum_comm
  simp only [hinner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul_sum]
  congr 1
  · rw [← Finset.card_filter]
  · have hsecond : ∑ y ∈ A, (if R y i then 0 else 1) =
        (A.filter (fun y => ¬ R y i)).card := by
      have h : ∀ y, (if R y i then 0 else 1) = (if ¬ R y i then 1 else 0) := by
        intro y
        by_cases h : R y i <;> simp [h]
      simp only [h]
      exact (Finset.card_filter (s := A) (p := fun y => ¬ R y i)).symm
    rw [hsecond]
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun y => R y i)
    omega

/-- Splitting a symmetric difference into two disjoint differences. -/
private lemma qs_symmDiff_card (s t : Finset β) :
    (s ∆ t).card = (s \ t).card + (t \ s).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx hy
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1

/-- The counting core: star and double-star bounds force `κ + 3 ≤ tree`. -/
private lemma qs_split_counting (A B : Finset β) (R : β → β → Prop) [DecidableRel R]
    {κ tree : ℕ} (hm2 : A.card + 2 ≤ B.card) (hκA : κ ≤ A.card)
    (hκB : ∀ i ∈ B, κ ≤ (A.filter (fun x => R x i)).card)
    (hstar : ∀ x ∈ A, 1 + (B.filter (R x)).card ≤ tree)
    (hdouble : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      2 + ((B.filter (R x)) ∆ (B.filter (R y))).card ≤ tree)
    (hκpos : 0 < κ) : κ + 3 ≤ tree := by
  classical
  set m := A.card with hm
  set c := B.card with hc
  set r : β → ℕ := fun i => (A.filter (fun x => R x i)).card with hr
  have hsum : ∑ x ∈ A, (B.filter (R x)).card = ∑ i ∈ B, r i := qs_sum_degrees_eq A B R
  by_contra hcon
  push Not at hcon
  have hd : ∀ x ∈ A, (B.filter (R x)).card ≤ κ + 1 := by
    intro x hx
    have := hstar x hx
    omega
  have hp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      ((B.filter (R x)) ∆ (B.filter (R y))).card ≤ κ := by
    intro x hx y hy hxy
    have := hdouble x hx y hy hxy
    omega
  have hTge : (m + 2) * κ ≤ ∑ x ∈ A, (B.filter (R x)).card := by
    rw [hsum]
    calc (m + 2) * κ ≤ c * κ := by rw [hm, hc]; exact Nat.mul_le_mul_right _ hm2
      _ = ∑ _i ∈ B, κ := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ B, r i := Finset.sum_le_sum fun i hi => hκB i hi
  have hTle : ∑ x ∈ A, (B.filter (R x)).card ≤ m * (κ + 1) := by
    calc ∑ x ∈ A, (B.filter (R x)).card ≤ ∑ _x ∈ A, (κ + 1) := Finset.sum_le_sum hd
      _ = m * (κ + 1) := by rw [Finset.sum_const, smul_eq_mul, ← hm]
  have hmκ : 2 * κ ≤ m := by
    have h := hTge.trans hTle
    rw [Nat.add_mul, Nat.mul_succ] at h
    omega
  have hmpos : 0 < m := by omega
  have hpairsum : ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R x)) ∆ (B.filter (R y))).card
      = 2 * ∑ i ∈ B, r i * (m - r i) := by
    have hsymm : ∀ x y, ((B.filter (R x)) ∆ (B.filter (R y))).card
        = ((B.filter (R x)) \ (B.filter (R y))).card
          + ((B.filter (R y)) \ (B.filter (R x))).card := fun x y => qs_symmDiff_card _ _
    simp_rw [hsymm, Finset.sum_add_distrib]
    have hswap : ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R y)) \ (B.filter (R x))).card
        = ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R x)) \ (B.filter (R y))).card := by
      rw [Finset.sum_comm]
    rw [hswap, ← two_mul]
    congr 1
    simpa [hr, hm] using qs_sum_sdiff_card A B R
  have hpairle : ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R x)) ∆ (B.filter (R y))).card
      ≤ m * (m - 1) * κ := by
    have hstep : ∀ x ∈ A,
        ∑ y ∈ A, ((B.filter (R x)) ∆ (B.filter (R y))).card ≤ (m - 1) * κ := by
      intro x hx
      rw [← Finset.sum_erase_add (s := A) (a := x)
        (f := fun y => ((B.filter (R x)) ∆ (B.filter (R y))).card) hx]
      have hdiag : ((B.filter (R x)) ∆ (B.filter (R x))).card = 0 := by simp
      rw [hdiag, Nat.add_zero]
      have h1 : ∑ y ∈ A.erase x, ((B.filter (R x)) ∆ (B.filter (R y))).card
          ≤ ∑ _y ∈ A.erase x, κ := by
        apply Finset.sum_le_sum
        intro y hy
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        exact hp x hx y (Finset.mem_of_mem_erase hy) hyx.symm
      have h2 : ∑ _y ∈ A.erase x, κ = (m - 1) * κ := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx, ← hm, Nat.mul_comm]
      exact h1.trans (le_of_eq h2)
    calc ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R x)) ∆ (B.filter (R y))).card
        ≤ ∑ _x ∈ A, (m - 1) * κ := Finset.sum_le_sum hstep
      _ = m * (m - 1) * κ := by
          rw [Finset.sum_const, smul_eq_mul, ← hm]
          ring
  have hA : κ * ∑ i ∈ B, (m - r i) ≤ ∑ i ∈ B, r i * (m - r i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact Nat.mul_le_mul_right _ (hκB i hi)
  have hB : ∑ i ∈ B, (m - r i) = c * m - ∑ i ∈ B, r i := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => by
      have h : (A.filter (fun x => R x i)).card ≤ A.card := Finset.card_filter_le _ _
      rwa [hr, hm]), Finset.sum_const, smul_eq_mul, hc]
  have hC : ∑ i ∈ B, r i ≤ m * (κ + 1) := hsum ▸ hTle
  have hD : m * (m + 1 - κ) ≤ c * m - ∑ i ∈ B, r i := by
    have h1 : c * m - m * (κ + 1) ≤ c * m - ∑ i ∈ B, r i :=
      Nat.sub_le_sub_left hC _
    have h2 : m * (m + 1 - κ) ≤ c * m - m * (κ + 1) := by
      have hcm : c * m - m * (κ + 1) = m * (c - (κ + 1)) := by
        rw [Nat.mul_comm c m, ← Nat.mul_sub_left_distrib]
      rw [hcm]
      apply Nat.mul_le_mul_left
      omega
    exact h2.trans h1
  have hE : m * (m - 1) * κ < 2 * (κ * (m * (m + 1 - κ))) := by
    have ht : (m + 1 - κ) + κ = m + 1 := Nat.sub_add_cancel (by omega)
    have hm1 : (m - 1) + 1 = m := Nat.succ_pred_eq_of_pos hmpos
    have h2t : m - 1 < 2 * (m + 1 - κ) := by omega
    have hpos : 0 < m * κ := Nat.mul_pos hmpos hκpos
    calc m * (m - 1) * κ = (m * κ) * (m - 1) := by ring
      _ < (m * κ) * (2 * (m + 1 - κ)) := (Nat.mul_lt_mul_left hpos).mpr h2t
      _ = 2 * (κ * (m * (m + 1 - κ))) := by ring
  have h1 : 2 * (κ * (m * (m + 1 - κ))) ≤ 2 * ∑ i ∈ B, r i * (m - r i) := by
    have hD' : κ * (m * (m + 1 - κ)) ≤ κ * (c * m - ∑ i ∈ B, r i) :=
      Nat.mul_le_mul_left κ hD
    have hA' : κ * (c * m - ∑ i ∈ B, r i) ≤ ∑ i ∈ B, r i * (m - r i) := by
      rw [← hB]
      exact hA
    exact Nat.mul_le_mul_left 2 (hD'.trans hA')
  have hpairle' : 2 * ∑ i ∈ B, r i * (m - r i) ≤ m * (m - 1) * κ := hpairsum ▸ hpairle
  omega

end QuasiCounting

/-- **Relaxed split counting.** For a vertex partition `K ∪ I = V` with `I` independent,
`|K| + 2 ≤ |I|`, and the double-star bound only on pairs of `K`-vertices, the bound
`κ(G) + 3 ≤ tree(G)` follows (the star bound is automatic). -/
theorem conjecture199_of_quasiSplit_non_tough (G : SimpleGraph α) [Nontrivial α]
    [DecidableRel G.Adj] (K I : Finset α) (hdisj : Disjoint K I)
    (hunion : K ∪ I = Finset.univ)
    (hIindep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj i j)
    (hconn : G.Connected) (hc : K.card + 2 ≤ I.card)
    (hdstar : ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      2 + ((I.filter (fun i => G.Adj x i)) ∆ (I.filter (fun i => G.Adj y i))).card
        ≤ largestInducedTreeSize G) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  classical
  have h2I : 2 ≤ I.card := by omega
  -- `K` is a separator (its complement is the independent set `I`)
  have hκK : vertexConnectivity G ≤ K.card := by
    apply vertexConnectivity_le_card_of_separator hconn (S := K)
    have hset : ((K : Set α)ᶜ) = (I : Set α) := by
      ext x
      simp only [Set.mem_compl_iff, Finset.mem_coe]
      constructor
      · intro hx
        rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ x) with h | h
        · exact absurd h hx
        · exact h
      · intro hx hK
        exact Finset.disjoint_left.mp hdisj hK hx
    rw [hset]
    exact not_connected_induce_of_indep hIindep h2I
  -- `κ` is at most the degree of every vertex of `I`
  have hκI : ∀ i ∈ I, vertexConnectivity G ≤ (K.filter (fun x => G.Adj x i)).card :=
    vertexConnectivity_le_card_filter_adj G hconn K I hdisj hunion hIindep
  -- the star bound is automatic in a split graph
  have hstar : ∀ x ∈ K, 1 + (I.filter (fun i => G.Adj x i)).card ≤
      largestInducedTreeSize G := by
    intro x hx
    have hxI : x ∉ I := Finset.disjoint_left.mp hdisj hx
    refine star_le_largestInducedTreeSize G (x := x) (I.filter (fun i => G.Adj x i)) ?_ ?_ ?_
    · simp only [Finset.mem_filter]
      rintro ⟨h, -⟩
      exact hxI h
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · intro y hy z hz hyz
      exact hIindep y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 hyz
  have hκpos : 0 < vertexConnectivity G := vertexConnectivity_pos_of_connected hconn
  by_contra hcon
  push Not at hcon
  have hstar' : ∀ x ∈ K, 1 + (I.filter (fun i => G.Adj x i)).card ≤
      vertexConnectivity G + 2 := by
    intro x hx
    have := hstar x hx
    omega
  have hdouble' : ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      2 + ((I.filter (fun i => G.Adj x i)) ∆ (I.filter (fun i => G.Adj y i))).card
        ≤ vertexConnectivity G + 2 := by
    intro x hx y hy hxy
    have := hdstar x hx y hy hxy
    omega
  have := qs_split_counting K I G.Adj hc hκK hκI hstar' hdouble' hκpos
  omega

/-! ## The `tree ≤ α` wall -/

section Wall

universe u

/-- If every connected non-traceable graph with `tree ≤ α` satisfies `κ + 3 ≤ tree`,
then Conjecture 199 holds for every graph. -/
theorem conjecture199_of_tree_le_alpha_wall
    (hwall : ∀ {β : Type u} [Fintype β] [DecidableEq β] [Nontrivial β] (H : SimpleGraph β),
      H.Connected → (¬ ∃ a b, ∃ p : H.Walk a b, p.IsHamiltonian) →
      largestInducedTreeSize H ≤ H.indepNum →
      vertexConnectivity H + 3 ≤ largestInducedTreeSize H) :
    ∀ {β : Type u} [Fintype β] [DecidableEq β] (H : SimpleGraph β),
      Conjecture199Statement H := by
  intro β _ _ H hconn hhyp
  by_contra hnoham
  have hN : Nontrivial β := by
    obtain ⟨x⟩ := hconn.nonempty
    rcases subsingleton_or_nontrivial β with hsub | hN
    · exact absurd ⟨x, x, Walk.nil, Walk.IsHamiltonian.of_subsingleton⟩ hnoham
    · exact hN
  haveI := hN
  have h4 : 4 ≤ largestInducedTreeSize H := by
    by_contra h
    exact hnoham (conjecture199_of_tree_le_three H hconn (by omega))
  have hle : largestInducedTreeSize H ≤ vertexConnectivity H + 2 := by omega
  have hα : vertexConnectivity H + 2 ≤ H.indepNum := by
    by_contra h
    exact hnoham (hamPath_of_alpha_le_kappa_add_one H hconn (by omega))
  have htreeα : largestInducedTreeSize H ≤ H.indepNum := le_trans hle hα
  have := hwall H hconn hnoham htreeα
  omega

end Wall

/-! ## The open regime `(R)` -/

/-- If the open regime `(R)` is empty, then Conjecture 199 holds: every non-traceable graph
with `tree - 2 ≤ κ` falls into `(R)`. -/
theorem conjecture199Statement_of_regime_R (G : SimpleGraph α) [Nontrivial α]
    (hR : ∀ H : SimpleGraph α, H.Connected →
      2 ≤ vertexConnectivity H →
      4 ≤ largestInducedTreeSize H →
      largestInducedTreeSize H ≤ vertexConnectivity H + 2 →
      vertexConnectivity H + 2 ≤ H.indepNum →
      (¬ ∃ a b, ∃ p : H.Walk a b, p.IsHamiltonian) →
      (∀ S : Finset α, S.card = vertexConnectivity H →
        ¬ (H.induce ((S : Set α)ᶜ)).Connected →
        Fintype.card (H.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ vertexConnectivity H) →
      False) :
    Conjecture199Statement G := by
  intro hconn hhyp
  by_contra hnoham
  have hκ2 : 2 ≤ vertexConnectivity G := by
    by_contra h
    exact hnoham (conjecture199_of_kappa_le_one G hconn (by omega) hhyp)
  have h4 : 4 ≤ largestInducedTreeSize G := by
    by_contra h
    exact hnoham (conjecture199_of_tree_le_three G hconn (by omega))
  have hle : largestInducedTreeSize G ≤ vertexConnectivity G + 2 := by omega
  have hα : vertexConnectivity G + 2 ≤ G.indepNum := by
    by_contra h
    exact hnoham (hamPath_of_alpha_le_kappa_add_one G hconn (by omega))
  have hmin : ∀ S : Finset α, S.card = vertexConnectivity G →
      ¬ (G.induce ((S : Set α)ᶜ)).Connected →
      Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ vertexConnectivity G := by
    intro S hS hsep
    by_contra hc
    exact hnoham (conjecture199Statement_of_minCut_ge_kappa_add_one G hconn S hS hsep
      (by omega) hconn hhyp)
  exact hR G hconn hκ2 h4 hle hα hnoham hmin

/-! ## Domination by an edge -/

/-- If `{u, v}` dominates `G` (with `u ~ v`) and `tree(G) ≤ 4` (in particular if `G` is
`K₁,₄`-free), then `α(G) ≤ 4`. -/
theorem domK2_indepNum_le_four (G : SimpleGraph α) {u v : α} (huv : u ≠ v)
    (huv_adj : G.Adj u v)
    (hdom : ∀ w, w = u ∨ w = v ∨ G.Adj u w ∨ G.Adj v w)
    (ht : largestInducedTreeSize G ≤ 4) :
    G.indepNum ≤ 4 := by
  classical
  obtain ⟨t, htind, htcard⟩ := exists_isNIndepSet_indepNum (G := G)
  rw [← htcard]
  have hind : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ G.Adj x y :=
    fun x hx y hy hxy => htind hx hy hxy
  by_contra h5
  have h5' : 5 ≤ t.card := by omega
  -- if one of `u`, `v` lies in `t`, the rest of `t` is a star at the other
  have case_mem : ∀ {w w' : α}, w ∈ t → w' ∉ t →
      (∀ y, y = w ∨ y = w' ∨ G.Adj w y ∨ G.Adj w' y) → G.Adj w w' → False := by
    intro w w' hw hw' hdom' hadj
    have hsub : ∀ y ∈ t, y ≠ w → G.Adj w' y := by
      intro y hy hyw
      rcases hdom' y with h | h | h | h
      · exact absurd h hyw
      · exact absurd (h ▸ hy) hw'
      · exact absurd h (hind w hw y hy h.ne)
      · exact h
    have hstar := star_le_largestInducedTreeSize G (x := w') (t.erase w)
      (fun h => hw' (Finset.mem_of_mem_erase h))
      (fun y hy => hsub y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy))
      (fun y hy z hz hyz =>
        hind y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz)
    have hcard : (t.erase w).card = t.card - 1 := Finset.card_erase_of_mem hw
    omega
  by_cases hu : u ∈ t
  · exact case_mem hu (fun hv => hind u hu v hv huv huv_adj) hdom huv_adj
  by_cases hv : v ∈ t
  · exact case_mem hv hu (fun y => by rcases hdom y with h | h | h | h <;> tauto) huv_adj.symm
  -- now neither `u` nor `v` is in `t`
  set A := t.filter (fun x => G.Adj u x) with hA
  set B := t.filter (fun x => G.Adj v x) with hB
  have hAsub : A ⊆ t := Finset.filter_subset _ _
  have hBsub : B ⊆ t := Finset.filter_subset _ _
  have hAcard : A.card ≤ 3 := by
    have hstar := star_le_largestInducedTreeSize G (x := u) A
      (fun h => hu (hAsub h)) (fun y hy => (Finset.mem_filter.mp hy).2)
      (fun y hy z hz hyz => hind y (hAsub hy) z (hAsub hz) hyz)
    omega
  have hBcard : B.card ≤ 3 := by
    have hstar := star_le_largestInducedTreeSize G (x := v) B
      (fun h => hv (hBsub h)) (fun y hy => (Finset.mem_filter.mp hy).2)
      (fun y hy z hz hyz => hind y (hBsub hy) z (hBsub hz) hyz)
    omega
  -- leaves of `A \ B` together with `v` form a star at `u`
  have hAB_le : (A \ B).card ≤ 2 := by
    have hLadj : ∀ y ∈ (A \ B) ∪ {v}, G.Adj u y := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
      · rw [Finset.mem_singleton.mp hy]
        exact huv_adj
    have hLne : u ∉ (A \ B) ∪ {v} := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hu (hAsub (Finset.mem_sdiff.mp h).1)
      · exact huv (Finset.mem_singleton.mp h)
    have hLind : ∀ y ∈ (A \ B) ∪ {v}, ∀ z ∈ (A \ B) ∪ {v}, y ≠ z → ¬ G.Adj y z := by
      intro y hy z hz hyz
      rcases Finset.mem_union.mp hy with hy | hy <;> rcases Finset.mem_union.mp hz with hz | hz
      · exact hind y (hAsub (Finset.mem_sdiff.mp hy).1) z (hAsub (Finset.mem_sdiff.mp hz).1) hyz
      · rw [Finset.mem_singleton] at hz
        subst hz
        intro hyv
        exact (Finset.mem_sdiff.mp hy).2
          (Finset.mem_filter.mpr ⟨hAsub (Finset.mem_sdiff.mp hy).1, hyv.symm⟩)
      · rw [Finset.mem_singleton] at hy
        subst hy
        intro hvy
        exact (Finset.mem_sdiff.mp hz).2
          (Finset.mem_filter.mpr ⟨hAsub (Finset.mem_sdiff.mp hz).1, hvy⟩)
      · rw [Finset.mem_singleton] at hy hz
        exact absurd (hy.trans hz.symm) hyz
    have hstar := star_le_largestInducedTreeSize G (x := u) ((A \ B) ∪ {v}) hLne hLadj hLind
    have hcard : ((A \ B) ∪ {v}).card = (A \ B).card + 1 := by
      rw [Finset.card_union_of_disjoint, Finset.card_singleton]
      rw [Finset.disjoint_singleton_right]
      intro h
      exact hv (hAsub (Finset.mem_sdiff.mp h).1)
    omega
  have hBA_le : (B \ A).card ≤ 2 := by
    have hLadj : ∀ y ∈ (B \ A) ∪ {u}, G.Adj v y := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
      · rw [Finset.mem_singleton.mp hy]
        exact huv_adj.symm
    have hLne : v ∉ (B \ A) ∪ {u} := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hv (hBsub (Finset.mem_sdiff.mp h).1)
      · exact huv.symm (Finset.mem_singleton.mp h)
    have hLind : ∀ y ∈ (B \ A) ∪ {u}, ∀ z ∈ (B \ A) ∪ {u}, y ≠ z → ¬ G.Adj y z := by
      intro y hy z hz hyz
      rcases Finset.mem_union.mp hy with hy | hy <;> rcases Finset.mem_union.mp hz with hz | hz
      · exact hind y (hBsub (Finset.mem_sdiff.mp hy).1) z (hBsub (Finset.mem_sdiff.mp hz).1) hyz
      · rw [Finset.mem_singleton] at hz
        subst hz
        intro hyu
        exact (Finset.mem_sdiff.mp hy).2
          (Finset.mem_filter.mpr ⟨hBsub (Finset.mem_sdiff.mp hy).1, hyu.symm⟩)
      · rw [Finset.mem_singleton] at hy
        subst hy
        intro huz
        exact (Finset.mem_sdiff.mp hz).2
          (Finset.mem_filter.mpr ⟨hBsub (Finset.mem_sdiff.mp hz).1, huz⟩)
      · rw [Finset.mem_singleton] at hy hz
        exact absurd (hy.trans hz.symm) hyz
    have hstar := star_le_largestInducedTreeSize G (x := v) ((B \ A) ∪ {u}) hLne hLadj hLind
    have hcard : ((B \ A) ∪ {u}).card = (B \ A).card + 1 := by
      rw [Finset.card_union_of_disjoint, Finset.card_singleton]
      rw [Finset.disjoint_singleton_right]
      intro h
      exact hu (hBsub (Finset.mem_sdiff.mp h).1)
    omega
  -- the double star with centres `u`, `v` and leaves `(A \ B) ∪ (B \ A)`
  have hpq : (A \ B).card + (B \ A).card ≤ 2 := by
    have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
    have hne : ∀ x ∈ (A \ B) ∪ (B \ A), (G.Adj x u ↔ ¬ G.Adj x v) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · have h1 : G.Adj u x := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
        have h2 : ¬ G.Adj x v := fun h =>
          (Finset.mem_sdiff.mp hx).2
            (Finset.mem_filter.mpr ⟨hAsub (Finset.mem_sdiff.mp hx).1, h.symm⟩)
        exact ⟨fun _ => h2, fun _ => h1.symm⟩
      · have h1 : G.Adj v x := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
        have h2 : ¬ G.Adj x u := fun h =>
          (Finset.mem_sdiff.mp hx).2
            (Finset.mem_filter.mpr ⟨hBsub (Finset.mem_sdiff.mp hx).1, h.symm⟩)
        exact ⟨fun h => absurd h h2, fun h => absurd h1.symm h⟩
    have hsome : ∀ x ∈ (A \ B) ∪ (B \ A), G.Adj x u ∨ G.Adj x v := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Or.inl ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2).symm
      · exact Or.inr ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2).symm
    have hind' : ∀ x ∈ (A \ B) ∪ (B \ A), ∀ y ∈ (A \ B) ∪ (B \ A), x ≠ y → ¬ G.Adj x y := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact hind x (hAsub (Finset.mem_sdiff.mp hx).1) y (hAsub (Finset.mem_sdiff.mp hy).1) hxy
      · exact hind x (hAsub (Finset.mem_sdiff.mp hx).1) y (hBsub (Finset.mem_sdiff.mp hy).1) hxy
      · exact hind x (hBsub (Finset.mem_sdiff.mp hx).1) y (hAsub (Finset.mem_sdiff.mp hy).1) hxy
      · exact hind x (hBsub (Finset.mem_sdiff.mp hx).1) y (hBsub (Finset.mem_sdiff.mp hy).1) hxy
    have huL : u ∉ (A \ B) ∪ (B \ A) := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hu (hAsub (Finset.mem_sdiff.mp h).1)
      · exact hu (hBsub (Finset.mem_sdiff.mp h).1)
    have hvL : v ∉ (A \ B) ∪ (B \ A) := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hv (hAsub (Finset.mem_sdiff.mp h).1)
      · exact hv (hBsub (Finset.mem_sdiff.mp h).1)
    have hds := double_star_le_largestInducedTreeSize G huv_adj ((A \ B) ∪ (B \ A))
      huL hvL hne hsome hind'
    have hcard : ((A \ B) ∪ (B \ A)).card = (A \ B).card + (B \ A).card :=
      Finset.card_union_of_disjoint hdisj
    omega
  -- every vertex of `t` is in `A ∪ B`
  have ht_sub : t ⊆ A ∪ B := by
    intro x hx
    rcases hdom x with rfl | rfl | h | h
    · exact absurd hx hu
    · exact absurd hx hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
  -- cardinality bookkeeping
  have hAcard' : A.card = (A \ B).card + (A ∩ B).card :=
    (Finset.card_sdiff_add_card_inter A B).symm
  have hBcard' : B.card = (B \ A).card + (A ∩ B).card := by
    have h := (Finset.card_sdiff_add_card_inter B A).symm
    rwa [Finset.inter_comm B A] at h
  have hUcard : (A ∪ B).card = (A \ B).card + (B \ A).card + (A ∩ B).card := by
    have h := Finset.card_union_add_card_inter A B
    omega
  have htle := Finset.card_le_card ht_sub
  omega

/-! ## Simplicial vertices -/

section Simplicial

/-- Deleting a simplicial vertex (its neighbourhood is a clique) from a connected
non-complete graph keeps the graph connected. -/
lemma connected_induce_compl_of_simplicial {G : SimpleGraph α} {v : α} (hconn : G.Connected)
    (hnot : ∃ x y : α, x ≠ y ∧ ¬ G.Adj x y)
    (hclique : (G.neighborSet v).Pairwise G.Adj) :
    (G.induce ({v}ᶜ : Set α)).Connected := by
  classical
  have hnonempty : Nonempty ↥({v}ᶜ : Set α) := by
    obtain ⟨x, y, hxy, -⟩ := hnot
    by_cases hx : x = v
    · refine ⟨⟨y, ?_⟩⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hy
      exact hxy (hx.trans hy.symm)
    · exact ⟨⟨x, by simpa using hx⟩⟩
  refine { preconnected := fun a b => ?_, nonempty := hnonempty }
  -- every component of `G - v` has a neighbour of `v`
  have hCneighbor : ∀ C : (G.induce ({v}ᶜ : Set α)).ConnectedComponent,
      ∃ s : ↥({v}ᶜ : Set α), s ∈ C ∧ G.Adj s.val v := by
    intro C
    obtain ⟨x, hx⟩ := C.nonempty_supp
    have hxne : (x : α) ≠ v := x.2
    obtain ⟨w⟩ : Nonempty (G.Walk (x : α) v) := hconn.preconnected x.val v
    have hxS : (x : α) ∈ {y : α | ∃ h : y ≠ v, (⟨y, h⟩ : ↥({v}ᶜ : Set α)) ∈ C} :=
      ⟨hxne, hx⟩
    have hvS : v ∉ {y : α | ∃ h : y ≠ v, (⟨y, h⟩ : ↥({v}ᶜ : Set α)) ∈ C} :=
      fun h => h.1 rfl
    obtain ⟨a, ha, b, hb, -, hab⟩ := exists_adj_of_mem_of_notMem w hxS hvS
    obtain ⟨hane, haC⟩ := ha
    have hbv : b = v := by
      by_contra hbne
      exact hb ⟨hbne, ConnectedComponent.mem_supp_of_adj_mem_supp C haC hab⟩
    exact ⟨⟨a, hane⟩, haC, hbv ▸ hab⟩
  have heq : ∀ C C' : (G.induce ({v}ᶜ : Set α)).ConnectedComponent,
      (∃ s, s ∈ C ∧ G.Adj s.val v) → (∃ s, s ∈ C' ∧ G.Adj s.val v) → C = C' := by
    rintro C C' ⟨s, hs, hsv⟩ ⟨t, ht, htv⟩
    have hmks : (G.induce ({v}ᶜ : Set α)).connectedComponentMk s = C :=
      (ConnectedComponent.mem_supp_iff C s).mp hs
    have hmkt : (G.induce ({v}ᶜ : Set α)).connectedComponentMk t = C' :=
      (ConnectedComponent.mem_supp_iff C' t).mp ht
    rw [← hmks, ← hmkt]
    by_cases hst : s = t
    · rw [hst]
    · exact ConnectedComponent.connectedComponentMk_eq_of_adj
        (hclique ((G.mem_neighborSet v (s : α)).mpr hsv.symm)
          ((G.mem_neighborSet v (t : α)).mpr htv.symm) (fun h => hst (Subtype.ext h)))
  obtain ⟨s, hs, hsv⟩ := hCneighbor ((G.induce ({v}ᶜ : Set α)).connectedComponentMk a)
  obtain ⟨t, ht, htv⟩ := hCneighbor ((G.induce ({v}ᶜ : Set α)).connectedComponentMk b)
  exact ConnectedComponent.eq.mp (heq _ _ ⟨s, hs, hsv⟩ ⟨t, ht, htv⟩)

/-- A nonempty proper vertex set closed under adjacency certifies disconnectedness. -/
lemma not_connected_of_isClosed_set {G : SimpleGraph α} {U : Set α}
    (hU : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ U) (hne : U.Nonempty)
    (hproper : ∃ y, y ∉ U) : ¬ G.Connected := by
  rintro ⟨hpre, -⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hproper
  obtain ⟨p⟩ := hpre x y
  obtain ⟨a, ha, b, hb, -, hab⟩ := exists_adj_of_mem_of_notMem p hx hy
  exact hb (hU a ha b hab)


/-- Variant of `connected_induce_compl_of_simplicial` that only needs the complement of
`v` to be nonempty instead of `G` being non-complete. -/
lemma connected_induce_compl_of_simplicial_of_exists_ne {G : SimpleGraph α} {v : α}
    (hconn : G.Connected) (hne : ∃ x : α, x ≠ v)
    (hclique : (G.neighborSet v).Pairwise G.Adj) :
    (G.induce ({v}ᶜ : Set α)).Connected := by
  classical
  have hnonempty : Nonempty ↥({v}ᶜ : Set α) := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, by simpa using hx⟩⟩
  refine { preconnected := fun a b => ?_, nonempty := hnonempty }
  -- every component of `G - v` has a neighbour of `v`
  have hCneighbor : ∀ C : (G.induce ({v}ᶜ : Set α)).ConnectedComponent,
      ∃ s : ↥({v}ᶜ : Set α), s ∈ C ∧ G.Adj s.val v := by
    intro C
    obtain ⟨x, hx⟩ := C.nonempty_supp
    have hxne : (x : α) ≠ v := x.2
    obtain ⟨w⟩ : Nonempty (G.Walk (x : α) v) := hconn.preconnected x.val v
    have hxS : (x : α) ∈ {y : α | ∃ h : y ≠ v, (⟨y, h⟩ : ↥({v}ᶜ : Set α)) ∈ C} :=
      ⟨hxne, hx⟩
    have hvS : v ∉ {y : α | ∃ h : y ≠ v, (⟨y, h⟩ : ↥({v}ᶜ : Set α)) ∈ C} :=
      fun h => h.1 rfl
    obtain ⟨a, ha, b, hb, -, hab⟩ := exists_adj_of_mem_of_notMem w hxS hvS
    obtain ⟨hane, haC⟩ := ha
    have hbv : b = v := by
      by_contra hbne
      exact hb ⟨hbne, ConnectedComponent.mem_supp_of_adj_mem_supp C haC hab⟩
    exact ⟨⟨a, hane⟩, haC, hbv ▸ hab⟩
  have heq : ∀ C C' : (G.induce ({v}ᶜ : Set α)).ConnectedComponent,
      (∃ s, s ∈ C ∧ G.Adj s.val v) → (∃ s, s ∈ C' ∧ G.Adj s.val v) → C = C' := by
    rintro C C' ⟨s, hs, hsv⟩ ⟨t, ht, htv⟩
    have hmks : (G.induce ({v}ᶜ : Set α)).connectedComponentMk s = C :=
      (ConnectedComponent.mem_supp_iff C s).mp hs
    have hmkt : (G.induce ({v}ᶜ : Set α)).connectedComponentMk t = C' :=
      (ConnectedComponent.mem_supp_iff C' t).mp ht
    rw [← hmks, ← hmkt]
    by_cases hst : s = t
    · rw [hst]
    · exact ConnectedComponent.connectedComponentMk_eq_of_adj
        (hclique ((G.mem_neighborSet v (s : α)).mpr hsv.symm)
          ((G.mem_neighborSet v (t : α)).mpr htv.symm) (fun h => hst (Subtype.ext h)))
  obtain ⟨s, hs, hsv⟩ := hCneighbor ((G.induce ({v}ᶜ : Set α)).connectedComponentMk a)
  obtain ⟨t, ht, htv⟩ := hCneighbor ((G.induce ({v}ᶜ : Set α)).connectedComponentMk b)
  exact ConnectedComponent.eq.mp (heq _ _ ⟨s, hs, hsv⟩ ⟨t, ht, htv⟩)

/-! ## Transporting connectedness between the two descriptions of `G - S - v` -/

/-- If `G - S - v` is connected (described inside `G - S`), then `G - v - S` is connected
(described inside `G - v`).  Both graphs are `G` induced on `{x | x ∉ S, x ≠ v}`. -/
lemma connected_induce_compl_image {G : SimpleGraph α} {v : α} (S : Finset ↥({v}ᶜ : Set α))
    (hv : v ∉ S.image Subtype.val)
    (h : ((G.induce ((S.image Subtype.val : Finset α) : Set α)ᶜ).induce
        ({⟨v, hv⟩}ᶜ : Set ↥((S.image Subtype.val : Finset α) : Set α)ᶜ)).Connected) :
    ((G.induce ({v}ᶜ : Set α)).induce (S : Set ↥({v}ᶜ : Set α))ᶜ).Connected := by
  classical
  let φ : ((G.induce ((S.image Subtype.val : Finset α) : Set α)ᶜ).induce
        ({⟨v, hv⟩}ᶜ : Set ↥((S.image Subtype.val : Finset α) : Set α)ᶜ)) →g
      ((G.induce ({v}ᶜ : Set α)).induce (S : Set ↥({v}ᶜ : Set α))ᶜ) :=
    { toFun := fun x =>
        ⟨⟨x.val.val, fun hxv => x.property (Subtype.ext hxv)⟩,
          fun hxS => x.val.property (Finset.mem_image.mpr
            ⟨⟨x.val.val, fun hxv => x.property (Subtype.ext hxv)⟩, hxS, rfl⟩)⟩
      map_rel' := fun h => h }
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨a, hav⟩, haS⟩
    have haS' : a ∉ S.image Subtype.val := by
      intro hmem
      obtain ⟨b, hbS, hba⟩ := Finset.mem_image.mp hmem
      exact haS ((Subtype.ext hba : b = ⟨a, hav⟩) ▸ hbS)
    refine ⟨⟨⟨a, haS'⟩, fun hc => hav (congrArg Subtype.val hc)⟩, ?_⟩
    exact Subtype.ext (Subtype.ext rfl)
  exact Connected.map φ hφ h

/-! ## Simplicial vertex connectivity monotonicity -/

/-- Deleting a simplicial vertex from a connected non-complete graph does not increase
vertex connectivity: `κ(G) ≤ κ(G - v)`. -/
theorem simplicial_vertexConnectivity_le (G : SimpleGraph α) {v : α} (hconn : G.Connected)
    (hnot : ∃ x y : α, x ≠ y ∧ ¬ G.Adj x y)
    (hclique : (G.neighborSet v).Pairwise G.Adj) :
    vertexConnectivity G ≤ vertexConnectivity (G.induce ({v}ᶜ : Set α)) := by
  classical
  set H : SimpleGraph ↥({v}ᶜ : Set α) := G.induce ({v}ᶜ : Set α) with hH
  have hHconn : H.Connected := by
    rw [hH]
    exact connected_induce_compl_of_simplicial hconn hnot hclique
  have hm : Fintype.card ↥({v}ᶜ : Set α) = Fintype.card α - 1 := by
    have h := Fintype.card_subtype_compl (α := α) (p := fun x => x = v)
    rwa [Fintype.card_subtype_eq] at h
  by_cases hcompl : ∀ a b : ↥({v}ᶜ : Set α), a ≠ b → H.Adj a b
  · -- Case B: `H` is complete, so `κ(H) = |V(H)| - 1 = n - 2`.
    have hκH : Fintype.card ↥({v}ᶜ : Set α) - 1 ≤ vertexConnectivity H := by
      unfold vertexConnectivity
      rw [ite_eq_left hHconn]
      apply le_csInf
      · -- `m - 1` is a cut size
        obtain ⟨a⟩ := hHconn.nonempty
        have hcard : (Finset.univ.erase a).card = Fintype.card ↥({v}ᶜ : Set α) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        exact ⟨Fintype.card ↥({v}ᶜ : Set α) - 1, Finset.univ.erase a, hcard, Or.inr hcard⟩
      · intro k hk
        obtain ⟨S, hScard, hsep | hcard⟩ := hk
        · -- a complete graph induced on a nonempty set is connected, so `Sᶜ = ∅`
          have hScompl : (Sᶜ : Finset ↥({v}ᶜ : Set α)) = ∅ := by
            by_contra hne
            have hnonempty : Nonempty ↥((S : Set ↥({v}ᶜ : Set α))ᶜ) := by
              obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
              exact ⟨⟨a, Finset.mem_compl.mp ha⟩⟩
            apply hsep
            refine { preconnected := fun a b => ?_, nonempty := hnonempty }
            by_cases hab : a = b
            · subst hab
              exact Reachable.refl _
            · exact Adj.reachable (hcompl a.val b.val (fun h => hab (Subtype.ext h)))
          have hS : S = Finset.univ := by
            ext a
            simp only [Finset.mem_univ, iff_true]
            by_contra h
            have : a ∈ (Sᶜ : Finset ↥({v}ᶜ : Set α)) := Finset.mem_compl.mpr h
            rw [hScompl] at this
            exact Finset.notMem_empty a this
          rw [hS, Finset.card_univ] at hScard
          omega
        · omega
    -- `κ(G) ≤ n - 2` because two non-adjacent vertices can be separated
    have hκG : vertexConnectivity G ≤ Fintype.card α - 2 := by
      obtain ⟨x, y, hxy, hnxy⟩ := hnot
      have h2 : ({x, y} : Finset α).card = 2 := by
        rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; exact hxy),
          Finset.card_singleton]
      have hTsep : ¬ (G.induce (((Finset.univ \ {x, y}) : Finset α) : Set α)ᶜ).Connected := by
        have hset : (((Finset.univ \ {x, y}) : Finset α) : Set α)ᶜ = ({x, y} : Set α) := by
          rw [Finset.coe_sdiff, Finset.coe_univ, Finset.coe_insert, Finset.coe_singleton]
          ext z
          simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ, true_and,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        rw [hset]
        have hx : x ∈ ({x, y} : Set α) := by simp
        have hy : y ∈ ({x, y} : Set α) := by simp
        refine not_connected_of_isClosed_set (G := G.induce ({x, y} : Set α))
          (U := {⟨x, hx⟩}) ?_ ?_ ?_
        · rintro z hz w hw
          rw [Set.mem_singleton_iff] at hz
          subst hz
          have hwxy : (w : α) = x ∨ (w : α) = y := by
            have := w.2
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
          rcases hwxy with hwx | hwy
          · rw [Set.mem_singleton_iff]
            exact Subtype.ext hwx
          · exact absurd (hwy ▸ hw) hnxy
        · exact ⟨⟨x, hx⟩, rfl⟩
        · refine ⟨⟨y, hy⟩, ?_⟩
          intro h
          exact hxy (Subtype.ext_iff.mp h).symm
      have := vertexConnectivity_le_card_of_separator hconn hTsep
      rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h2] at this
    have hmn : Fintype.card α - 2 = Fintype.card ↥({v}ᶜ : Set α) - 1 := by
      have hpos : 1 ≤ Fintype.card ↥({v}ᶜ : Set α) :=
        Fintype.card_pos_iff.mpr hHconn.nonempty
      omega
    omega
  · -- Case A: `H` is not complete; take a minimum cut `S` of `H`.
    push Not at hcompl
    obtain ⟨a, b, hab, hnab⟩ := hcompl
    obtain ⟨S, hScard, hSsep⟩ := exists_minCut_of_not_complete H hHconn ⟨a, b, hab, hnab⟩
    rcases eq_or_ne S Finset.univ with hS | hSne
    · -- `S = univ`: then `κ(H) = |V(H)| = n - 1 ≥ κ(G)`.
      rw [hS, Finset.card_univ] at hScard
      calc vertexConnectivity G ≤ Fintype.card α - 1 := vertexConnectivity_le_card_sub_one G
        _ = Fintype.card ↥({v}ᶜ : Set α) := hm.symm
        _ = vertexConnectivity H := hScard
    · -- `S ≠ univ`: the image of `S` in `G` is a separator of the same size.
      have hvS' : v ∉ S.image Subtype.val := by
        intro h
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
        exact x.2 (by simpa using hx)
      have hS'card : (S.image Subtype.val).card = S.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hsepG : ¬ (G.induce (((S.image Subtype.val) : Finset α) : Set α)ᶜ).Connected := by
        intro hG'conn
        have hne' : ∃ x : ↥(((S.image Subtype.val) : Finset α) : Set α)ᶜ, x ≠ ⟨v, hvS'⟩ := by
          have hex : ∃ y : ↥({v}ᶜ : Set α), y ∉ S := by
            by_contra hcon
            push Not at hcon
            exact hSne (Finset.eq_univ_of_forall hcon)
          obtain ⟨y, hy⟩ := hex
          have hy' : y.val ∉ S.image Subtype.val := by
            intro hmem
            obtain ⟨z, hzS, hzy⟩ := Finset.mem_image.mp hmem
            exact hy ((Subtype.ext hzy : z = y) ▸ hzS)
          exact ⟨⟨y.val, hy'⟩, fun h => y.2 (Subtype.ext_iff.mp h)⟩
        have hclique' : ((G.induce (((S.image Subtype.val) : Finset α) : Set α)ᶜ).neighborSet
            ⟨v, hvS'⟩).Pairwise
            (G.induce (((S.image Subtype.val) : Finset α) : Set α)ᶜ).Adj := by
          intro x hx y hy hxy
          exact hclique hx hy (fun h => hxy (Subtype.ext h))
        have hWconn := connected_induce_compl_of_simplicial_of_exists_ne
          (G := G.induce (((S.image Subtype.val) : Finset α) : Set α)ᶜ)
          (v := ⟨v, hvS'⟩) hG'conn hne' hclique'
        exact hSsep (connected_induce_compl_image S hvS' hWconn)
      have := vertexConnectivity_le_card_of_separator hconn hsepG
      rwa [hS'card, hScard] at this

end Simplicial

/-! ## Theorem 11: non-tough separators up to `2κ - 1` -/

section NonToughSmallSep

variable {G : SimpleGraph α}

/-- Each component of `G - S` is touched by at least `κ(G)` vertices of `S`. -/
theorem vertexConnectivity_le_card_touchSet (hconn : G.Connected) {S : Finset α}
    (hc : 2 ≤ Nat.card (SubComp G S)) (C : SubComp G S) :
    vertexConnectivity G ≤ (touchSet G S C).card := by
  classical
  have hsep : ¬ (G.induce (((touchSet G S C) : Finset α) : Set α)ᶜ).Connected := by
    intro hcon
    letI := Fintype.ofFinite (SubComp G S)
    have h2 : 1 < Fintype.card (SubComp G S) := by
      rw [Nat.card_eq_fintype_card] at hc
      omega
    obtain ⟨C', hC'⟩ := Fintype.exists_ne_of_one_lt_card h2 C
    obtain ⟨x, hx⟩ := C.nonempty_supp
    obtain ⟨y, hy⟩ := C'.nonempty_supp
    have hxT : (x : α) ∉ touchSet G S C := fun h => x.2 ((mem_touchSet.mp h).1)
    have hyT : (y : α) ∉ touchSet G S C := by
      rw [mem_touchSet]
      rintro ⟨-, z, hz, hyz⟩
      have hzC : (G.induce ((S : Set α)ᶜ)).connectedComponentMk z = C :=
        (ConnectedComponent.mem_supp_iff C z).mp hz
      have hyz' : (G.induce ((S : Set α)ᶜ)).Adj y z := hyz
      have hyC : y ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        rw [ConnectedComponent.connectedComponentMk_eq_of_adj hyz', hzC]
      exact hC' (ConnectedComponent.eq_of_common_vertex hy hyC)
    obtain ⟨w⟩ : Nonempty ((G.induce (((touchSet G S C) : Finset α) : Set α)ᶜ).Walk
        ⟨x, hxT⟩ ⟨y, hyT⟩) := hcon.preconnected _ _
    let φ : (G.induce (((touchSet G S C) : Finset α) : Set α)ᶜ) →g G :=
      { toFun := Subtype.val, map_rel' := fun h => h }
    let w' : G.Walk (x : α) (y : α) := w.map φ
    have hsupp : ∀ z ∈ w'.support, z ∉ touchSet G S C := by
      intro z hz
      have hz' : z ∈ (w.map φ).support := hz
      rw [Walk.support_map] at hz'
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hz'
      exact a.2
    have hbad : ∀ z ∈ S, z ∈ w'.support → touch G S z C → False := by
      intro z hzS hzw hzt
      exact hsupp z hzw ((mem_touchSet).mpr ⟨hzS, hzt⟩)
    have hyC := comp_mem_of_walk_avoid (S := S) (C := C) x.2 hx w' hbad y.2
    exact hC' (ConnectedComponent.eq_of_common_vertex hy hyC)
  exact vertexConnectivity_le_card_of_separator hconn hsep

/-- The attachment double count against `κ`: `κ(G) * c(G - S) ≤ ∑_{s ∈ S} deg_S(s)`. -/
theorem vertexConnectivity_mul_card_le_sum_attachDeg (hconn : G.Connected) {S : Finset α}
    (hc : 2 ≤ Nat.card (SubComp G S)) :
    vertexConnectivity G * Nat.card (SubComp G S) ≤ ∑ s ∈ S, attachDeg G S s := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  have hid : ∑ s ∈ S, attachDeg G S s = ∑ C : SubComp G S, (touchSet G S C).card := by
    calc ∑ s ∈ S, attachDeg G S s
        = ∑ s ∈ S, ∑ C : SubComp G S, (if touch G S s C then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro s _
            rw [attachDeg_eq_attachSet_card, attachSet, Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ C : SubComp G S, ∑ s ∈ S, (if touch G S s C then 1 else 0) := Finset.sum_comm
      _ = ∑ C : SubComp G S, (touchSet G S C).card := by
            apply Finset.sum_congr rfl
            intro C _
            rw [touchSet, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hid]
  calc vertexConnectivity G * Nat.card (SubComp G S)
      = ∑ _C : SubComp G S, vertexConnectivity G := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card,
            mul_comm]
    _ ≤ ∑ C : SubComp G S, (touchSet G S C).card :=
        Finset.sum_le_sum fun C _ => vertexConnectivity_le_card_touchSet hconn hc C

/-- A vertex of `S` touching `d` components of `G - S` gives an induced star `K_{1,d}`,
hence `1 + d ≤ tree(G)`. -/
theorem star_le_largestInducedTreeSize_of_attachDeg {S : Finset α} {s : α} (hs : s ∈ S) :
    1 + attachDeg G S s ≤ largestInducedTreeSize G := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  set L : Finset (SubComp G S) := attachSet G S s with hL
  let rep : SubComp G S → α := fun C =>
    if h : touch G S s C then ((Classical.choose h : ↥((S : Set α)ᶜ)) : α) else s
  have hrep_notS : ∀ C ∈ L, rep C ∉ S := by
    intro C hC
    rw [hL, mem_attachSet] at hC
    simp only [rep, dif_pos hC]
    exact (Classical.choose hC).2
  have hrep_adj : ∀ C ∈ L, G.Adj s (rep C) := by
    intro C hC
    rw [hL, mem_attachSet] at hC
    simp only [rep, dif_pos hC]
    exact (Classical.choose_spec hC).2
  have hrep_mem : ∀ (D) (hD : D ∈ L),
      (⟨rep D, hrep_notS D hD⟩ : ↥((S : Set α)ᶜ)) ∈ D := by
    intro C hC
    rw [hL, mem_attachSet] at hC
    simp only [rep, dif_pos hC]
    exact (Classical.choose_spec hC).1
  have hLcard : L.card = attachDeg G S s := by
    rw [hL, attachDeg_eq_attachSet_card]
  have hrep_inj : ∀ C ∈ L, ∀ C' ∈ L, rep C = rep C' → C = C' := by
    intro C hC C' hC' heq
    have h1 : (⟨rep C, hrep_notS C hC⟩ : ↥((S : Set α)ᶜ)) ∈ C := hrep_mem C hC
    have h2 : (⟨rep C, hrep_notS C hC⟩ : ↥((S : Set α)ᶜ)) ∈ C' := by
      have h := hrep_mem C' hC'
      have hsub : (⟨rep C', hrep_notS C' hC'⟩ : ↥((S : Set α)ᶜ)) =
          ⟨rep C, hrep_notS C hC⟩ := Subtype.ext heq.symm
      rwa [hsub] at h
    exact ConnectedComponent.eq_of_common_vertex h1 h2
  have himage : (L.image rep).card = L.card :=
    Finset.card_image_of_injOn fun C hC C' hC' heq => hrep_inj C hC C' hC' heq
  have hLs : s ∉ L.image rep := by
    rw [Finset.mem_image]
    rintro ⟨C, hC, hCs⟩
    exact hrep_notS C hC (hCs ▸ hs)
  have hLadj : ∀ y ∈ L.image rep, G.Adj s y := by
    intro y hy
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hy
    exact hrep_adj C hC
  have hLind : ∀ y ∈ L.image rep, ∀ z ∈ L.image rep, y ≠ z → ¬ G.Adj y z := by
    intro y hy z hz hyz
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hz
    exact not_adj_of_mem_ne (fun h => hyz (by rw [h])) (hrep_mem C hC) (hrep_mem C' hC')
  have hstar := star_le_largestInducedTreeSize G (L.image rep) hLs hLadj hLind
  rw [himage, hLcard] at hstar
  exact hstar

/-- **Theorem 11.** If `S` is a separator with `|S| ≤ 2κ - 1` and `c(G - S) ≥ |S| + 2`,
then `tree(G) ≥ κ + 3`. -/
theorem conjecture199_of_non_tough_small_sep (G : SimpleGraph α) [Nontrivial α]
    (hconn : G.Connected) (S : Finset α)
    (hsmall : S.card ≤ 2 * vertexConnectivity G - 1)
    (hbad : S.card + 2 ≤ Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  classical
  set κ := vertexConnectivity G with hκ
  have hκpos : 0 < κ := vertexConnectivity_pos_of_connected hconn
  have hbad' : S.card + 2 ≤ Nat.card (SubComp G S) := by
    have h := hbad
    rwa [Fintype.card_eq_nat_card] at h
  have hc2 : 2 ≤ Nat.card (SubComp G S) := by omega
  have hcount := vertexConnectivity_mul_card_le_sum_attachDeg hconn hc2
  by_contra hcon
  push Not at hcon
  have hdeg_le : ∀ s ∈ S, attachDeg G S s ≤ κ + 1 := by
    intro s hs
    by_contra h
    have hstar := star_le_largestInducedTreeSize_of_attachDeg (G := G) hs
    omega
  have hsum_le : ∑ s ∈ S, attachDeg G S s ≤ S.card * (κ + 1) := by
    calc ∑ s ∈ S, attachDeg G S s ≤ ∑ _s ∈ S, (κ + 1) := Finset.sum_le_sum hdeg_le
      _ = S.card * (κ + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hkey : κ * (S.card + 2) ≤ S.card * (κ + 1) := by
    calc κ * (S.card + 2) ≤ κ * Nat.card (SubComp G S) := Nat.mul_le_mul_left κ hbad'
      _ ≤ ∑ s ∈ S, attachDeg G S s := hcount
      _ ≤ S.card * (κ + 1) := hsum_le
  have h2κ : 2 * κ ≤ S.card := by
    have h1 : κ * (S.card + 2) = 2 * κ + S.card * κ := by ring
    have h2 : S.card * (κ + 1) = S.card + S.card * κ := by ring
    omega
  have hsmall' : S.card ≤ 2 * κ - 1 := hsmall
  omega

/-- **Theorem 11, statement form.** -/
theorem conjecture199Statement_of_non_tough_small_sep (G : SimpleGraph α) [Nontrivial α]
    (hconn : G.Connected) (S : Finset α)
    (hsmall : S.card ≤ 2 * vertexConnectivity G - 1)
    (hbad : S.card + 2 ≤ Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    Conjecture199Statement G := by
  intro _ hhyp
  exfalso
  have htree := conjecture199_of_non_tough_small_sep G hconn S hsmall hbad
  omega

end NonToughSmallSep

/-! ## Lemma S with `r = 3` and the `A = ∅` case -/

section CutStructure

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- A component of `C - z` is touched by `z` when `C` is connected. -/
private lemma exists_adj_z_of_component {C : SimpleGraph β} (hconn : C.Connected) (z : β)
    (D : SubComp C {z}) :
    ∃ x : ↥(({z} : Finset β) : Set β)ᶜ, x ∈ D ∧ C.Adj z x := by
  classical
  obtain ⟨y, hy⟩ := D.nonempty_supp
  have hyz : (y : β) ≠ z := by
    have := y.2
    simpa using this
  obtain ⟨w⟩ : Nonempty (C.Walk (y : β) z) := hconn.preconnected y z
  have hyS : (y : β) ∈ {v : β | ∃ h : v ∉ ({z} : Finset β),
      (⟨v, h⟩ : ↥(({z} : Finset β) : Set β)ᶜ) ∈ D} := ⟨by simpa using hyz, hy⟩
  have hzS : z ∉ {v : β | ∃ h : v ∉ ({z} : Finset β),
      (⟨v, h⟩ : ↥(({z} : Finset β) : Set β)ᶜ) ∈ D} := by
    rintro ⟨h, -⟩
    exact h (Finset.mem_singleton_self z)
  obtain ⟨a, ha, b, hb, -, hab⟩ := exists_adj_of_mem_of_notMem w hyS hzS
  obtain ⟨haz, haD⟩ := ha
  have hbz : b = z := by
    by_contra hbz
    refine hb ⟨?_, ConnectedComponent.mem_supp_of_adj_mem_supp D haD hab⟩
    intro h
    exact hbz (Finset.mem_singleton.mp h)
  exact ⟨⟨a, haz⟩, haD, (hbz ▸ hab).symm⟩

/-- If `C` is connected with `tree(C) ≤ 4`, every vertex deletion leaves at most three
components (a `K₁,₄` would otherwise be induced). -/
theorem cut_components_le_three_of_tree_le_four (C : SimpleGraph β) (hconn : C.Connected)
    (ht : largestInducedTreeSize C ≤ 4) (z : β) :
    Fintype.card (SubComp C {z}) ≤ 3 := by
  classical
  have hz : z ∈ ({z} : Finset β) := Finset.mem_singleton_self z
  have h := attachDeg_le_three C ({z} : Finset β) hz ht
  have hattach : attachDeg C ({z} : Finset β) z = Nat.card (SubComp C {z}) := by
    rw [attachDeg_eq_attachSet_card]
    have hset : attachSet C {z} z = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro D
      rw [mem_attachSet]
      exact exists_adj_z_of_component hconn z D
    rw [hset, Finset.card_univ, Fintype.card_eq_nat_card]
  rw [hattach] at h
  rwa [Fintype.card_eq_nat_card]

/-- With exactly three components, `z` is complete to `C - z` and every component is a
clique (`r = 3` rigidity). -/
theorem r3_cut_complete_and_cliques (C : SimpleGraph β) (hconn : C.Connected)
    (ht : largestInducedTreeSize C ≤ 4) {z : β}
    (h3 : Fintype.card (SubComp C {z}) = 3) :
    (∀ x : ↥(({z} : Finset β) : Set β)ᶜ, C.Adj z x) ∧
      (∀ D : SubComp C {z}, ∀ x ∈ D, ∀ y ∈ D, x ≠ y → C.Adj x y) := by
  classical
  have h3' : Nat.card (SubComp C {z}) = 3 := by
    have h := h3
    rwa [Fintype.card_eq_nat_card] at h
  have hz : z ∈ ({z} : Finset β) := Finset.mem_singleton_self z
  have hne : ∀ D : SubComp C {z}, ∃ x, x ∈ D ∧ C.Adj z x := exists_adj_z_of_component hconn z
  have hattach : attachDeg C ({z} : Finset β) z = 3 := by
    rw [attachDeg_eq_attachSet_card]
    have hset : attachSet C {z} z = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro D
      rw [mem_attachSet]
      exact hne D
    rw [hset, Finset.card_univ, Fintype.card_eq_nat_card, h3']
  constructor
  · intro x
    exact clique_of_attachDeg_three C ht hz hattach (mem_attachSet.mpr (hne _))
      ConnectedComponent.connectedComponentMk_mem
  · intro D x hx y hy hxy
    by_contra hna
    have hDcard : (Finset.univ.erase D).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ D), Finset.card_univ,
        Fintype.card_eq_nat_card, h3']
    obtain ⟨D', D'', hD'D'', hTeq⟩ := Finset.card_eq_two.mp hDcard
    have hD'mem : D' ∈ Finset.univ.erase D := hTeq ▸ Finset.mem_insert_self D' {D''}
    have hD''mem : D'' ∈ Finset.univ.erase D :=
      hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self D'')
    have hD'ne : D' ≠ D := (Finset.mem_erase.mp hD'mem).1
    have hD''ne : D'' ≠ D := (Finset.mem_erase.mp hD''mem).1
    obtain ⟨p, hp, hzp⟩ := hne D'
    obtain ⟨q, hq, hzq⟩ := hne D''
    have hzx : C.Adj z x := clique_of_attachDeg_three C ht hz hattach
      (mem_attachSet.mpr (hne _)) ConnectedComponent.connectedComponentMk_mem
    have hzy : C.Adj z y := clique_of_attachDeg_three C ht hz hattach
      (mem_attachSet.mpr (hne _)) ConnectedComponent.connectedComponentMk_mem
    -- the star with centre `z` and leaves `x, y, p, q`
    have hzL : z ∉ ({(x : β), (y : β), (p : β), (q : β)} : Finset β) := by
      intro h
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact x.2 (by simpa [h] using Finset.mem_singleton_self z)
      · exact y.2 (by simpa [h] using Finset.mem_singleton_self z)
      · exact p.2 (by simpa [h] using Finset.mem_singleton_self z)
      · exact q.2 (by simpa [h] using Finset.mem_singleton_self z)
    have hadj : ∀ a ∈ ({(x : β), (y : β), (p : β), (q : β)} : Finset β), C.Adj z a := by
      intro a ha
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hzx
      · exact hzy
      · exact hzp
      · exact hzq
    have hxp : (x : β) ≠ (p : β) := by
      intro h
      have h' : x = p := Subtype.ext h
      exact hD'ne (ConnectedComponent.eq_of_common_vertex hp (h' ▸ hx))
    have hxq : (x : β) ≠ (q : β) := by
      intro h
      have h' : x = q := Subtype.ext h
      exact hD''ne (ConnectedComponent.eq_of_common_vertex hq (h' ▸ hx))
    have hyp : (y : β) ≠ (p : β) := by
      intro h
      have h' : y = p := Subtype.ext h
      exact hD'ne (ConnectedComponent.eq_of_common_vertex hp (h' ▸ hy))
    have hyq : (y : β) ≠ (q : β) := by
      intro h
      have h' : y = q := Subtype.ext h
      exact hD''ne (ConnectedComponent.eq_of_common_vertex hq (h' ▸ hy))
    have hpq : (p : β) ≠ (q : β) := by
      intro h
      have h' : p = q := Subtype.ext h
      exact hD'D'' (ConnectedComponent.eq_of_common_vertex hp (h' ▸ hq))
    have hxy' : (x : β) ≠ (y : β) := fun h => hxy (Subtype.ext h)
    have hind : ∀ a ∈ ({(x : β), (y : β), (p : β), (q : β)} : Finset β),
        ∀ b ∈ ({(x : β), (y : β), (p : β), (q : β)} : Finset β), a ≠ b → ¬ C.Adj a b := by
      intro a ha b hb hab
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hna
      · exact not_adj_of_mem_ne hD'ne.symm hx hp
      · exact not_adj_of_mem_ne hD''ne.symm hx hq
      · exact fun h => hna h.symm
      · exact absurd rfl hab
      · exact not_adj_of_mem_ne hD'ne.symm hy hp
      · exact not_adj_of_mem_ne hD''ne.symm hy hq
      · exact fun h => not_adj_of_mem_ne hD'ne.symm hx hp h.symm
      · exact fun h => not_adj_of_mem_ne hD'ne.symm hy hp h.symm
      · exact absurd rfl hab
      · exact not_adj_of_mem_ne hD'D'' hp hq
      · exact fun h => not_adj_of_mem_ne hD''ne.symm hx hq h.symm
      · exact fun h => not_adj_of_mem_ne hD''ne.symm hy hq h.symm
      · exact fun h => not_adj_of_mem_ne hD'D'' hp hq h.symm
      · exact absurd rfl hab
    have hLcard : ({(x : β), (y : β), (p : β), (q : β)} : Finset β).card = 4 := by
      rw [Finset.card_eq_four]
      exact ⟨(x : β), (y : β), (p : β), (q : β), hxy', hxp, hxq, hyp, hyq, hpq, rfl⟩
    have hstar := star_le_largestInducedTreeSize C ({(x : β), (y : β), (p : β), (q : β)})
      hzL hadj hind
    rw [hLcard] at hstar
    omega

/-- In a `{K₁,₄}`-free graph `G`, if `C` is connected and `u, v` dominate it with `u`
isolated from `C`, `v` complete to `C` and `u ~ v`, then `α(C) ≤ 2` and `C` is traceable. -/
theorem traceable_of_domK2_isolated (G : SimpleGraph α) (C : Finset α) {u v : α}
    (huC : u ∉ C) (hvC : v ∉ C) (hcu : ∀ x ∈ C, ¬ G.Adj u x) (hcv : ∀ x ∈ C, G.Adj v x)
    (huv : G.Adj u v)
    (hK14 : ∀ a b c d e : α, Function.Injective ![a, b, c, d, e] → G.Adj a b → G.Adj a c →
      G.Adj a d → G.Adj a e → ¬ G.Adj b c → ¬ G.Adj b d → ¬ G.Adj b e → ¬ G.Adj c d →
      ¬ G.Adj c e → ¬ G.Adj d e → False)
    (hconn : (G.induce (C : Set α)).Connected) :
    (G.induce (C : Set α)).indepNum ≤ 2 ∧
      ∃ a b : ↥(C : Set α), ∃ p : (G.induce (C : Set α)).Walk a b, p.IsHamiltonian := by
  classical
  have hα2 : (G.induce (C : Set α)).indepNum ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ (G.induce (C : Set α)).indepNum := by omega
    obtain ⟨t, ht⟩ := exists_isNIndepSet_indepNum (G := G.induce (C : Set α))
    have htcard : t.card = (G.induce (C : Set α)).indepNum := ht.card_eq
    obtain ⟨t', ht'sub, ht'card⟩ := Finset.exists_subset_card_eq (s := t) (by omega : 3 ≤ t.card)
    rw [Finset.card_eq_three] at ht'card
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht'card
    have htmem : ∀ x ∈ ({a, b, c} : Finset ↥(C : Set α)), x ∈ t := fun x hx => ht'sub hx
    have hna : ∀ x ∈ ({a, b, c} : Finset ↥(C : Set α)),
        ∀ y ∈ ({a, b, c} : Finset ↥(C : Set α)), x ≠ y →
        ¬ (G.induce (C : Set α)).Adj x y :=
      fun x hx y hy hxy => ht.isIndepSet (htmem x hx) (htmem y hy) hxy
    exact hK14 v u a b c
      (injective_five huv.ne.symm (fun h => hvC (h ▸ a.2)) (fun h => hvC (h ▸ b.2))
        (fun h => hvC (h ▸ c.2)) (fun h => huC (h ▸ a.2)) (fun h => huC (h ▸ b.2))
        (fun h => huC (h ▸ c.2)) (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h))
        (fun h => hbc (Subtype.ext h)))
      (huv.symm) (hcv a a.2) (hcv b b.2) (hcv c c.2)
      (hcu a a.2) (hcu b b.2) (hcu c c.2)
      (hna a (by simp) b (by simp) hab) (hna a (by simp) c (by simp) hac)
      (hna b (by simp) c (by simp) hbc)
  refine ⟨hα2, ?_⟩
  rcases subsingleton_or_nontrivial ↥(C : Set α) with hsub | hnt
  · obtain ⟨x⟩ := hconn.nonempty
    exact ⟨x, x, Walk.nil, Walk.IsHamiltonian.of_subsingleton⟩
  · haveI := hnt
    exact hamPath_of_alpha_le_two (G.induce (C : Set α)) hconn
      (fun {a b c} hab hac hbc h1 h2 h3 => by
        have hind : ({a, b, c} : Finset ↥(C : Set α)).card ≤ (G.induce (C : Set α)).indepNum := by
          apply IsIndepSet.card_le_indepNum
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact h1
          · exact h2
          · exact fun h => h1 h.symm
          · exact absurd rfl hxy
          · exact h3
          · exact fun h => h2 h.symm
          · exact fun h => h3 h.symm
          · exact absurd rfl hxy
        have hcard : ({a, b, c} : Finset ↥(C : Set α)).card = 3 := by
          rw [Finset.card_eq_three]
          exact ⟨a, b, c, hab, hac, hbc, rfl⟩
        omega)

/-- **W8-LemmaS-R2, Lemma 3.** Let `C` be connected, `z ∈ C`, and `D2` the vertex set of a
component of `C - z` (connected, closed under `C`-adjacency away from `z`). Then `C_sub`, the
induced subgraph on `D2 ∪ {z}`, is connected, and `z` is not a cut vertex of `C_sub`
(`C_sub - z = C[D2]` is connected). -/
theorem C_sub_connected {C : SimpleGraph β} (hconn : C.Connected) {z : β} {D2 : Set β}
    (hzD2 : z ∉ D2) (hD2conn : (C.induce D2).Connected)
    (hclosed : ∀ x ∈ D2, ∀ y, C.Adj x y → y ≠ z → y ∈ D2) :
    (C.induce (D2 ∪ {z})).Connected ∧
      ((C.induce (D2 ∪ {z})).induce
        ({w : ↥(D2 ∪ {z}) | (w : β) ≠ z} : Set ↥(D2 ∪ {z}))).Connected := by
  classical
  have hzadj : ∃ b ∈ D2, C.Adj z b := by
    obtain ⟨d, hd⟩ := hD2conn.nonempty
    obtain ⟨p⟩ := hconn.preconnected d z
    obtain ⟨a, ha, b, hb, -, hab⟩ := exists_adj_of_mem_of_notMem p hd hzD2
    have hbz : b = z := by
      by_contra hbz
      exact hb (hclosed a ha b hab hbz)
    exact ⟨a, ha, hbz ▸ hab.symm⟩
  constructor
  · obtain ⟨b, hb, hzb⟩ := hzadj
    have hsingle : (C.induce ({z} : Set β)).Preconnected := Preconnected.of_subsingleton
    exact connected_induce_union (G := C) hD2conn.preconnected hsingle
      (v := b) (w := z) hb (Set.mem_singleton z) hzb.symm
  · let e : (C.induce (D2 ∪ {z})).induce
          ({w : ↥(D2 ∪ {z}) | (w : β) ≠ z} : Set ↥(D2 ∪ {z})) ≃g C.induce D2 :=
      { toFun := fun w => ⟨w.1.1, by
          rcases w.1.2 with h | h
          · exact h
          · exact absurd h w.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inl x.2⟩, fun h => hzD2 (h ▸ x.2)⟩
        left_inv := fun w => Subtype.ext (Subtype.ext rfl)
        right_inv := fun x => Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    exact hD2conn.map e.symm.toHom e.symm.surjective

end CutStructure

/-! ## General list and walk helpers -/

/-- In a walk from a vertex of `C` to a vertex outside `C` there is an edge leaving `C`. -/
lemma w7_exists_adj_exit {β : Type*} {H : SimpleGraph β} {C : Set β} :
    ∀ {x y : β} (p : H.Walk x y), x ∈ C → y ∉ C → ∃ a b, a ∈ C ∧ b ∉ C ∧ H.Adj a b
  | _, _, .nil, hx, hy => absurd hx hy
  | _, _, .cons (v := z) h p, hx, hy => by
      by_cases hz : z ∈ C
      · exact w7_exists_adj_exit p hz hy
      · exact ⟨_, z, hx, hz, h⟩

/-- A nonempty proper set closed under adjacency certifies disconnectedness. -/
lemma w7_not_connected_of_closed {β : Type*} {H : SimpleGraph β} {A : Set β}
    (hclosed : ∀ a ∈ A, ∀ b, H.Adj a b → b ∈ A) (hne : A.Nonempty)
    (hproper : ∃ b, b ∉ A) : ¬ H.Connected := by
  rintro ⟨hpre, -⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hproper
  obtain ⟨p⟩ := hpre x y
  obtain ⟨a, b, ha, hb, hab⟩ := w7_exists_adj_exit p hx hy
  exact hb (hclosed a ha b hab)

/-- The induced graph on a subtype of a finset is isomorphic to the graph induced on the
image of the finset. -/
noncomputable def w7_induceInduceIso (G : SimpleGraph α) (s : Set α) (T : Set s) :
    (G.induce s).induce T ≃g G.induce (Subtype.val '' T) where
  toEquiv :=
    (Equiv.subtypeSubtypeEquivSubtypeExists (· ∈ s) (fun x => x ∈ T)).trans
      (Equiv.subtypeEquivRight fun x => by
        constructor
        · rintro ⟨hxs, hxT⟩
          exact ⟨⟨x, hxs⟩, hxT, rfl⟩
        · rintro ⟨y, hyT, hyx⟩
          refine ⟨hyx ▸ y.2, ?_⟩
          have hsub : (⟨x, hyx ▸ y.2⟩ : s) = y := by
            apply Subtype.ext
            exact hyx.symm
          rw [hsub]
          exact hyT)
  map_rel_iff' := Iff.rfl

/-- An induced subgraph has no larger largest induced tree than the graph. -/
lemma w7_largestInducedTreeSize_induce_le (G : SimpleGraph α) (s : Set α)
    [Fintype s] [DecidableEq s] [Nonempty s] :
    largestInducedTreeSize (G.induce s) ≤ largestInducedTreeSize G := by
  classical
  rw [largestInducedTreeSize_def, largestInducedTreeSize_def]
  apply csSup_le
  · obtain ⟨x⟩ := ‹Nonempty s›
    exact ⟨1, {x}, by simpa using induce_singleton_isTree (G.induce s) x, by simp⟩
  · rintro k ⟨T, hT, rfl⟩
    exact le_csSup (inducedTreeSizes_bddAbove G)
      ⟨T.image Subtype.val, by
        have hiso := w7_induceInduceIso G s (T : Set s)
        have h' : (G.induce (Subtype.val '' (T : Set s))).IsTree := hiso.isTree_iff.mp hT
        rwa [← Finset.coe_image] at h', by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]⟩

/-- Any induced tree contained in `s` bounds the largest induced tree of `G` restricted to `s`. -/
lemma w7_card_le_of_isTree_subset {G : SimpleGraph α} {s : Set α} {S : Finset α}
    (hS : (G.induce (S : Set α)).IsTree) (hsub : ∀ x ∈ S, x ∈ s) :
    S.card ≤ largestInducedTreeSize (G.induce s) := by
  classical
  let T : Finset s := S.attach.image (fun x => (⟨x.1, hsub x.1 x.2⟩ : s))
  have hTcard : T.card = S.card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Subtype.ext (congrArg (fun z : s => (z : α)) hxy)
  have hTtree : ((G.induce s).induce (T : Set s)).IsTree := by
    have hiso := w7_induceInduceIso G s (T : Set s)
    refine hiso.isTree_iff.mpr ?_
    have himg : (Subtype.val '' (T : Set s)) = (S : Set α) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, ha, hay⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        have hax : a.1 = y.1 := congrArg Subtype.val hay
        rw [← hax]
        exact a.2
      · intro hx
        refine ⟨⟨x, hsub x hx⟩, ?_, rfl⟩
        simp only [T, Finset.mem_coe, Finset.mem_image]
        exact ⟨⟨x, hx⟩, Finset.mem_attach S ⟨x, hx⟩, rfl⟩
    rw [himg]
    exact hS
  have hle := le_largestInducedTreeSize (G.induce s) hTtree
  rwa [hTcard] at hle

/-! ## Swapping adjacent true twins -/

/-- For adjacent true twins, swapping them preserves adjacency. -/
lemma w7_swap_adj_of_adj {G : SimpleGraph α} {u v : α} (huv : u ≠ v) (huv_adj : G.Adj u v)
    (htwins : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) :
    ∀ x y, G.Adj x y → G.Adj (Equiv.swap u v x) (Equiv.swap u v y) := by
  intro x y hxy
  by_cases hxu : x = u
  · rw [hxu] at hxy ⊢
    rw [Equiv.swap_apply_left]
    by_cases hyu : y = u
    · rw [hyu] at hxy ⊢
      rw [Equiv.swap_apply_left]
      exact absurd rfl hxy.ne
    by_cases hyv : y = v
    · rw [hyv] at hxy ⊢
      rw [Equiv.swap_apply_right]
      exact hxy.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]
      exact (htwins y hyu hyv).mp hxy
  · by_cases hxv : x = v
    · rw [hxv] at hxy ⊢
      rw [Equiv.swap_apply_right]
      by_cases hyu : y = u
      · rw [hyu] at hxy ⊢
        rw [Equiv.swap_apply_left]
        exact hxy.symm
      by_cases hyv : y = v
      · rw [hyv] at hxy ⊢
        rw [Equiv.swap_apply_right]
        exact absurd rfl hxy.ne
      · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]
        exact (htwins y hyu hyv).mpr hxy
    · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
      by_cases hyu : y = u
      · rw [hyu] at hxy ⊢
        rw [Equiv.swap_apply_left]
        exact ((htwins x hxu hxv).mp hxy.symm).symm
      by_cases hyv : y = v
      · rw [hyv] at hxy ⊢
        rw [Equiv.swap_apply_right]
        exact ((htwins x hxu hxv).mpr hxy.symm).symm
      · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]
        exact hxy

/-- Swapping adjacent true twins preserves adjacency (iff form). -/
lemma w7_swap_adj {G : SimpleGraph α} {u v : α} (huv : u ≠ v) (huv_adj : G.Adj u v)
    (htwins : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) (x y : α) :
    G.Adj (Equiv.swap u v x) (Equiv.swap u v y) ↔ G.Adj x y :=
  ⟨fun h => by
    have h' := w7_swap_adj_of_adj huv huv_adj htwins _ _ h
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_self] at h',
  w7_swap_adj_of_adj huv huv_adj htwins x y⟩

/-- Transporting an induced subgraph along a graph automorphism. -/
noncomputable def w7_isoInduce (G : SimpleGraph α) (σ : α ≃ α)
    (hσ : ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) (s : Set α) :
    G.induce s ≃g G.induce (σ '' s) where
  toFun := fun x => ⟨σ x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun := fun y => ⟨σ.symm y.1, by
    obtain ⟨a, ha, hay⟩ := y.2
    rw [← hay, Equiv.symm_apply_apply]
    exact ha⟩
  left_inv := fun x => by simp
  right_inv := fun y => by
    apply Subtype.ext
    obtain ⟨a, ha, hay⟩ := y.2
    simp
  map_rel_iff' := fun {x y} => hσ x.1 y.1

/-- The swap of `u` and `v` maps the complement of `u` onto the complement of `v`. -/
lemma w7_swap_compl_image {u v : α} (huv : u ≠ v) :
    Equiv.swap u v '' ({u}ᶜ : Set α) = ({v}ᶜ : Set α) := by
  ext x
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ h
    have hyu : y = u := by
      have h' := (Equiv.swap_apply_eq_iff (x := u) (y := v) (z := y) (w := v)).mp h
      rwa [Equiv.swap_apply_right] at h'
    exact hy hyu
  · intro hx
    refine ⟨Equiv.swap u v x, ?_, Equiv.swap_apply_self u v x⟩
    intro h
    apply hx
    have h' := (Equiv.swap_apply_eq_iff (x := u) (y := v) (z := x) (w := u)).mp h
    rwa [Equiv.swap_apply_left] at h'

/-! ## A tree cannot have two adjacent leaves on at least three vertices -/

lemma w7_no_adjacent_leaves {β : Type*} [Fintype β] [DecidableEq β] {T : SimpleGraph β}
    (hT : T.IsTree) {u v : β} (huv : T.Adj u v)
    (hu : ∀ w, T.Adj u w → w = v) (hv : ∀ w, T.Adj v w → w = u)
    (h3 : 3 ≤ Fintype.card β) : False := by
  classical
  have hdeg : T.degree u = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    exact ⟨v, huv, fun w hw => hu w hw⟩
  have hconn' : (T.induce {u}ᶜ).Connected :=
    hT.connected.induce_compl_singleton_of_degree_eq_one hdeg
  have hvu : v ≠ u := huv.ne.symm
  have hv' : v ∈ ({u}ᶜ : Set β) := by simpa using hvu
  have hcard' : 2 ≤ Fintype.card ↥({u}ᶜ : Set β) := by
    have h := Fintype.card_subtype_compl (α := β) (p := fun x => x = u)
    rw [Fintype.card_subtype_eq] at h
    change 2 ≤ Fintype.card { x : β // ¬ x = u }
    omega
  obtain ⟨z, hz⟩ :=
    Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ↥({u}ᶜ : Set β)) ⟨v, hv'⟩
  have hiso : ∀ w : ↥({u}ᶜ : Set β), ¬ (T.induce {u}ᶜ).Adj ⟨v, hv'⟩ w := by
    intro w hw
    have hwu : (w : β) = u := hv w hw
    exact w.2 (by simpa using hwu)
  obtain ⟨p⟩ := hconn'.preconnected ⟨v, hv'⟩ z
  cases p with
  | nil => exact hz rfl
  | cons h _ => exact hiso _ h

/-! ## Equal largest induced tree after deleting one of two true twins -/

theorem trueTwins_tree_eq (G : SimpleGraph α) {u v : α} (huv : u ≠ v) (huv_adj : G.Adj u v)
    (htwins : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) (hcard : 3 ≤ Fintype.card α)
    (hconn : G.Connected) :
    largestInducedTreeSize (G.induce ({u}ᶜ : Set α)) = largestInducedTreeSize G := by
  classical
  have hswap := w7_swap_adj huv huv_adj htwins
  apply le_antisymm
  · haveI : Nonempty ↥({u}ᶜ : Set α) := by
      rw [← Fintype.card_pos_iff]
      have h := Fintype.card_subtype_compl (α := α) (p := fun x => x = u)
      rw [Fintype.card_subtype_eq] at h
      change 0 < Fintype.card { x : α // ¬ x = u }
      omega
    exact w7_largestInducedTreeSize_induce_le G ({u}ᶜ : Set α)
  · rw [largestInducedTreeSize_def]
    apply csSup_le
    · obtain ⟨x⟩ := hconn.nonempty
      exact ⟨1, {x}, by simpa using induce_singleton_isTree G x, by simp⟩
    · rintro k ⟨S, hS, rfl⟩
      by_cases huS : u ∈ S
      · by_cases hvS : v ∈ S
        · have huvT : (G.induce (S : Set α)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := huv_adj
          have hnoU : ∀ w ∈ S, w ≠ u → w ≠ v → ¬ G.Adj u w := by
            intro w hwS hwu hwv hadj
            have hvw : G.Adj v w := (htwins w hwu hwv).mp hadj
            have hcl : (G.induce (S : Set α)).IsNClique 3 {⟨u, huS⟩, ⟨v, hvS⟩, ⟨w, hwS⟩} := by
              rw [SimpleGraph.is3Clique_triple_iff]
              exact ⟨huv_adj, hadj, hvw⟩
            exact hS.isAcyclic.cliqueFree_three _ hcl
          have hnoV : ∀ w ∈ S, w ≠ u → w ≠ v → ¬ G.Adj v w := by
            intro w hwS hwu hwv hadj
            exact hnoU w hwS hwu hwv ((htwins w hwu hwv).mpr hadj)
          have hNTu : ∀ w, (G.induce (S : Set α)).Adj ⟨u, huS⟩ w → w = ⟨v, hvS⟩ := by
            intro w hw
            by_contra hne
            have hwv : w.1 ≠ v := fun h => hne (Subtype.ext h)
            have hwu : w.1 ≠ u := fun h => hw.ne (Subtype.ext h).symm
            exact hnoU w.1 w.2 hwu hwv hw
          have hNTv : ∀ w, (G.induce (S : Set α)).Adj ⟨v, hvS⟩ w → w = ⟨u, huS⟩ := by
            intro w hw
            by_contra hne
            have hwu : w.1 ≠ u := fun h => hne (Subtype.ext h)
            have hwv : w.1 ≠ v := fun h => hw.ne (Subtype.ext h).symm
            exact hnoV w.1 w.2 hwu hwv hw
          have hS2 : S.card = 2 := by
            have hge : 2 ≤ S.card := by
              have hsub : ({u, v} : Finset α) ⊆ S := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact huS
                · rw [Finset.mem_singleton] at hx'
                  exact hx' ▸ hvS
              have hle := Finset.card_le_card hsub
              rwa [Finset.card_pair huv] at hle
            by_contra hne
            have h3 : 3 ≤ Fintype.card ↥(S : Set α) := by
              have hcS : Fintype.card ↥(S : Set α) = S.card := by simp
              omega
            exact w7_no_adjacent_leaves hS huvT hNTu hNTv h3
          have hex : ∃ x, x ≠ u ∧ G.Adj v x := by
            by_contra h
            have hN : ∀ x, x ≠ u → ¬ G.Adj v x := by
              intro x hx hadj
              exact h ⟨x, hx, hadj⟩
            have hcl : ∀ a ∈ ({u, v} : Set α), ∀ b, G.Adj a b → b ∈ ({u, v} : Set α) := by
              intro a ha b hab
              have ha' : a = u ∨ a = v := by simpa using ha
              rcases ha' with hau | hav
              · rw [hau] at hab
                by_cases hbu : b = u
                · simp [hbu]
                by_cases hbv : b = v
                · simp [hbv]
                · exact absurd ((htwins b hbu hbv).mp hab) (hN b hbu)
              · rw [hav] at hab
                by_cases hbu : b = u
                · simp [hbu]
                · exact absurd hab (hN b hbu)
            have hproper : ∃ b, b ∉ ({u, v} : Set α) := by
              by_contra h'
              have hall : ∀ b, b ∈ ({u, v} : Set α) := by
                intro b
                by_contra hb
                exact h' ⟨b, hb⟩
              have hsub : (Finset.univ : Finset α) ⊆ ({u, v} : Finset α) := fun x _ => by
                simpa using hall x
              have hle := Finset.card_le_card hsub
              rw [Finset.card_univ] at hle
              have h2 : ({u, v} : Finset α).card = 2 := Finset.card_pair huv
              omega
            exact w7_not_connected_of_closed hcl ⟨u, by simp⟩ hproper hconn
          obtain ⟨x, hxu, hvx⟩ := hex
          have hK2' : (G.induce ({v, x} : Set α)).IsTree :=
            ProofGen.Conjecture84.induced_pair_isTree G hvx
          have hK2 : (G.induce ((({v, x} : Finset α) : Set α))).IsTree := by
            rw [Finset.coe_insert, Finset.coe_singleton]
            exact hK2'
          have hsub2 : ∀ z ∈ ({v, x} : Finset α), z ∈ ({u}ᶜ : Set α) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · simpa using huv.symm
            · simpa using hxu
          have hle2 := w7_card_le_of_isTree_subset hK2 hsub2
          have h2 : ({v, x} : Finset α).card = 2 := Finset.card_pair hvx.ne
          omega
        · have hS'tree : (G.induce (((S.image (Equiv.swap u v)) : Finset α) : Set α)).IsTree := by
            have h := w7_isoInduce G (Equiv.swap u v) (fun x y => hswap x y) (S : Set α)
            rw [← Finset.coe_image] at h
            exact h.isTree_iff.mp hS
          have hS'card : (S.image (Equiv.swap u v)).card = S.card :=
            Finset.card_image_of_injective _ (Equiv.swap u v).injective
          have huS' : u ∉ S.image (Equiv.swap u v) := by
            intro h
            obtain ⟨y, hyS, hyu⟩ := Finset.mem_image.mp h
            have hyv : y = v := by
              have h' := (Equiv.swap_apply_eq_iff (x := u) (y := v) (z := y) (w := u)).mp hyu
              rwa [Equiv.swap_apply_left] at h'
            exact hvS (hyv ▸ hyS)
          have hsub' : ∀ x ∈ S.image (Equiv.swap u v), x ∈ ({u}ᶜ : Set α) := by
            intro x hx hxsing
            rw [Set.mem_singleton_iff] at hxsing
            exact huS' (hxsing ▸ hx)
          have hle := w7_card_le_of_isTree_subset hS'tree hsub'
          omega
      · have hsub : ∀ x ∈ S, x ∈ ({u}ᶜ : Set α) := by
          intro x hx hxsing
          rw [Set.mem_singleton_iff] at hxsing
          exact huS (hxsing ▸ hx)
        exact w7_card_le_of_isTree_subset hS hsub

/-! ## Traceability is preserved by swapping true twins -/

theorem trueTwins_traceable_iff (G : SimpleGraph α) {u v : α} (huv : u ≠ v)
    (huv_adj : G.Adj u v)
    (htwins : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (hcard : 3 ≤ Fintype.card α) (hconn : G.Connected) :
    (∃ a b, ∃ p : (G.induce ({u}ᶜ : Set α)).Walk a b, p.IsHamiltonian) ↔
      (∃ a b, ∃ p : (G.induce ({v}ᶜ : Set α)).Walk a b, p.IsHamiltonian) := by
  classical
  have hswap := w7_swap_adj huv huv_adj htwins
  have e : G.induce ({u}ᶜ : Set α) ≃g G.induce ({v}ᶜ : Set α) := by
    have h := w7_isoInduce G (Equiv.swap u v) (fun x y => hswap x y) ({u}ᶜ)
    rwa [w7_swap_compl_image huv] at h
  constructor
  · rintro ⟨a, b, p, hp⟩
    exact ⟨e a, e b, p.map e.toHom,
      (Walk.isHamiltonian_map ⟨e.injective, e.surjective⟩).mpr hp⟩
  · rintro ⟨a, b, p, hp⟩
    exact ⟨e.symm a, e.symm b, p.map e.symm.toHom,
      (Walk.isHamiltonian_map ⟨e.symm.injective, e.symm.surjective⟩).mpr hp⟩

/-! ## A Hamiltonian path of `G - u` extends to one of `G` -/

theorem trueTwins_traceable (G : SimpleGraph α) {u v : α} (huv : u ≠ v)
    (huv_adj : G.Adj u v)
    (htwins : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (hcard : 3 ≤ Fintype.card α) (hconn : G.Connected)
    (htrace : ∃ a b, ∃ p : (G.induce ({u}ᶜ : Set α)).Walk a b, p.IsHamiltonian) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨a, b, p, hp⟩ := htrace
  have hv' : v ∈ ({u}ᶜ : Set α) := by simpa using huv.symm
  let v' : ↥({u}ᶜ : Set α) := ⟨v, hv'⟩
  let φ : G.induce ({u}ᶜ : Set α) →g G := (Embedding.induce ({u}ᶜ)).toHom
  have hφ : ∀ x : ↥({u}ᶜ : Set α), φ x = ↑x := fun x => rfl
  let p' : G.Walk (φ a) (φ b) := p.map φ
  have hp'_support : p'.support = (p.support).map φ := Walk.support_map φ p
  have hp'_count_u : p'.support.count u = 0 := by
    rw [List.count_eq_zero, hp'_support]
    intro hmem
    obtain ⟨y, -, hy⟩ := List.mem_map.mp hmem
    exact y.2 hy
  have hp'_count_ne : ∀ x : α, x ≠ u → p'.support.count x = 1 := by
    intro x hx
    have hxs : x ∈ ({u}ᶜ : Set α) := by simpa using hx
    have hnodup : p'.support.Nodup := by
      rw [hp'_support]
      exact List.Nodup.map (fun y z hyz => Subtype.ext hyz) hp.isPath.support_nodup
    have hmem : x ∈ p'.support := by
      rw [hp'_support]
      exact List.mem_map.mpr ⟨⟨x, hxs⟩, hp.mem_support ⟨x, hxs⟩, rfl⟩
    exact List.count_eq_one_of_mem hnodup hmem
  have hvmem : v' ∈ p.support := hp.mem_support v'
  obtain ⟨i, hi_lt, hget_support⟩ := List.mem_iff_getElem.mp hvmem
  have hi_le : i ≤ p.length := by
    rw [Walk.length_support] at hi_lt
    omega
  have hget : p.getVert i = v' := by
    rw [← hget_support]
    exact (Walk.support_getElem_eq_getVert p hi_lt).symm
  by_cases hi0 : i = 0
  · have ha : a = v' := by
      rw [← Walk.getVert_zero p, ← hi0, hget]
    have hpa : φ a = v := by rw [ha]; exact hφ v'
    refine ⟨u, φ b, Walk.cons huv_adj (p'.copy hpa rfl), fun x => ?_⟩
    rw [Walk.support_cons, Walk.support_copy]
    by_cases hx : x = u
    · rw [hx, List.count_cons_self, hp'_count_u]
    · rw [List.count_cons_of_ne (Ne.symm hx), hp'_count_ne x hx]
  · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
    let j : ℕ := i - 1
    have hji : j + 1 = i := Nat.succ_pred_eq_of_pos hipos
    have hjlt : j < p.length := by omega
    have hadjH : (G.induce ({u}ᶜ : Set α)).Adj (p.getVert j) (p.getVert i) := by
      have h := p.adj_getVert_succ hjlt
      rwa [hji] at h
    have hju : (p.getVert j : α) ≠ u := (p.getVert j).2
    have hjv : (p.getVert j : α) ≠ v := by
      intro h
      have h1 : p.getVert j = p.getVert i :=
        Subtype.ext (h.trans (congrArg Subtype.val hget).symm)
      have h2 : j = i := hp.isPath.getVert_injOn (le_of_lt hjlt) hi_le h1
      omega
    have h1adj : G.Adj (φ (p.getVert j)) u := by
      rw [hφ]
      have hG : G.Adj (p.getVert j : α) v := by
        have h' : G.Adj (p.getVert j : α) ((p.getVert i : ↥({u}ᶜ : Set α)) : α) := hadjH
        rwa [congrArg Subtype.val hget] at h'
      exact ((htwins _ hju hjv).mpr hG.symm).symm
    let preG : G.Walk (φ a) (φ (p.getVert j)) := (p.take j).map φ
    let sufG : G.Walk v (φ b) :=
      ((p.drop i).map φ).copy (by simp [φ, v', hget]) rfl
    have hsuf_support : sufG.support = p'.support.drop i := by
      dsimp only [sufG]
      rw [Walk.support_copy, Walk.support_map, Walk.drop_support_eq_support_drop_min,
        List.map_drop, ← hp'_support, Nat.min_eq_left hi_le]
    let q : G.Walk (φ a) (φ b) := ((preG.concat h1adj).concat huv_adj).append sufG
    have hq_support :
        q.support = p'.support.take i ++ [u] ++ [v] ++ p'.support.drop (i + 1) := by
      dsimp only [q, preG]
      rw [Walk.support_append, Walk.support_concat, Walk.support_concat, Walk.support_map,
        Walk.support_take, hji, List.map_take, ← hp'_support, hsuf_support, List.tail_drop]
    have hdrop : p'.support.drop i = v :: p'.support.drop (i + 1) := by
      have h1 : p'.support.drop i = (p.support.drop i).map φ := by
        rw [hp'_support, ← List.map_drop]
      rw [h1, List.drop_eq_getElem_cons hi_lt, hget_support, List.map_cons,
        hp'_support, ← List.map_drop, hφ]
    have hsplit : p'.support = p'.support.take i ++ [v] ++ p'.support.drop (i + 1) := by
      calc p'.support = p'.support.take i ++ p'.support.drop i := (List.take_append_drop i _).symm
        _ = p'.support.take i ++ (v :: p'.support.drop (i + 1)) := by rw [hdrop]
        _ = p'.support.take i ++ [v] ++ p'.support.drop (i + 1) := by
              rw [List.append_assoc]
              rfl
    have hperm : List.Perm q.support (p'.support ++ [u]) := by
      have hq : q.support =
          p'.support.take i ++ ([u] ++ ([v] ++ p'.support.drop (i + 1))) := by
        rw [hq_support, List.append_assoc, List.append_assoc]
      rw [hq]
      have h1 : List.Perm
          (p'.support.take i ++ ([u] ++ ([v] ++ p'.support.drop (i + 1))))
          (p'.support.take i ++ (([v] ++ p'.support.drop (i + 1)) ++ [u])) :=
        List.Perm.append_left _ List.perm_append_comm
      refine h1.trans ?_
      rw [← List.append_assoc, ← List.append_assoc, ← hsplit]
    have hcount : ∀ x, q.support.count x = p'.support.count x + ([u] : List α).count x := by
      intro x
      rw [hperm.count_eq x, List.count_append]
    have hcount_u : q.support.count u = 1 := by
      rw [hcount, hp'_count_u, List.count_cons_self]
      simp
    have hcount_ne : ∀ x, x ≠ u → q.support.count x = 1 := by
      intro x hx
      rw [hcount, hp'_count_ne x hx, List.count_cons_of_ne (Ne.symm hx), List.count_nil]
    exact ⟨φ a, φ b, q, fun x => by
      by_cases hx : x = u
      · rw [hx]
        exact hcount_u
      · exact hcount_ne x hx⟩

/-- Traceability of `G - u` implies traceability of `G` for a true twin `u` of `v`.
Only this direction is recorded: the converse fails in general (a Hamiltonian path of `G`
need not survive the deletion of `u`), so no iff is claimed. -/
theorem trueTwins_traceable_of_erase (G : SimpleGraph α) {u v : α} (huv : u ≠ v)
    (huv_adj : G.Adj u v)
    (htwins : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (hcard : 3 ≤ Fintype.card α) (hconn : G.Connected)
    (htrace : ∃ a b, ∃ p : (G.induce ({u}ᶜ : Set α)).Walk a b, p.IsHamiltonian) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian :=
  trueTwins_traceable G huv huv_adj htwins hcard hconn htrace

/-! ## W8-Push: extending Theorem 11 past `|S| = 2κ` -/

/-- **W8-Push, counting branch.** If `S` is a separator with `|S| ≤ 2κ` and
`c(G - S) ≥ 2κ + 3`, then `tree(G) ≥ κ + 3`. -/
theorem conjecture199_of_many_components (G : SimpleGraph α) [Nontrivial α]
    (hconn : G.Connected) (S : Finset α)
    (hS : S.card ≤ 2 * vertexConnectivity G)
    (hbad : 2 * vertexConnectivity G + 3 ≤
      Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  classical
  set κ := vertexConnectivity G with hκ
  have hκpos : 0 < κ := vertexConnectivity_pos_of_connected hconn
  have hbad' : 2 * κ + 3 ≤ Nat.card (SubComp G S) := by
    have h := hbad
    rw [Fintype.card_eq_nat_card] at h
    exact h
  have hc2 : 2 ≤ Nat.card (SubComp G S) := by omega
  have hcount := vertexConnectivity_mul_card_le_sum_attachDeg hconn hc2
  by_contra hcon
  push Not at hcon
  have hdeg_le : ∀ s ∈ S, attachDeg G S s ≤ κ + 1 := by
    intro s hs
    by_contra h
    have hstar := star_le_largestInducedTreeSize_of_attachDeg (G := G) hs
    omega
  have hsum_le : ∑ s ∈ S, attachDeg G S s ≤ S.card * (κ + 1) := by
    calc ∑ s ∈ S, attachDeg G S s ≤ ∑ _s ∈ S, (κ + 1) := Finset.sum_le_sum hdeg_le
      _ = S.card * (κ + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hkey : 2 * (κ * κ) + 3 * κ ≤ S.card * κ + S.card := by
    have e1 : κ * (2 * κ + 3) = 2 * (κ * κ) + 3 * κ := by ring
    have e2 : S.card * (κ + 1) = S.card * κ + S.card := by ring
    calc 2 * (κ * κ) + 3 * κ = κ * (2 * κ + 3) := e1.symm
      _ ≤ κ * Nat.card (SubComp G S) := Nat.mul_le_mul_left κ hbad'
      _ ≤ ∑ s ∈ S, attachDeg G S s := hcount
      _ ≤ S.card * (κ + 1) := hsum_le
      _ = S.card * κ + S.card := e2
  have hle : S.card * κ + S.card ≤ 2 * (κ * κ) + 2 * κ := by
    have e2 : (2 * κ) * (κ + 1) = 2 * (κ * κ) + 2 * κ := by ring
    calc S.card * κ + S.card = S.card * (κ + 1) := by ring
      _ ≤ (2 * κ) * (κ + 1) := Nat.mul_le_mul_right _ hS
      _ = 2 * (κ * κ) + 2 * κ := e2
  omega

/-- **W8-Push, tight reduction.** If `S` is a separator with `|S| ≤ 2κ`, `c(G - S) ≥ |S| + 2`
and `tree(G) ≤ κ + 2`, then all the inequalities in the counting argument of Theorem 11 are
tight: `|S| = 2κ`, `c(G - S) = 2κ + 2`, every `s ∈ S` touches exactly `κ + 1` components and
every component is touched by exactly `κ` vertices of `S`. -/
theorem tight_of_sep_card_le_two_mul_kappa (G : SimpleGraph α) [Nontrivial α]
    (hconn : G.Connected) (S : Finset α)
    (hS : S.card ≤ 2 * vertexConnectivity G)
    (hbad : S.card + 2 ≤ Fintype.card (SubComp G S))
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2) :
    S.card = 2 * vertexConnectivity G ∧
      Fintype.card (SubComp G S) = 2 * vertexConnectivity G + 2 ∧
      (∀ s ∈ S, attachDeg G S s = vertexConnectivity G + 1) ∧
      (∀ C : SubComp G S, (touchSet G S C).card = vertexConnectivity G) := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  set κ := vertexConnectivity G with hκ
  have hκpos : 0 < κ := vertexConnectivity_pos_of_connected hconn
  have hbad' : S.card + 2 ≤ Nat.card (SubComp G S) := by
    have h := hbad
    rwa [Fintype.card_eq_nat_card] at h
  have hc2 : 2 ≤ Nat.card (SubComp G S) := by omega
  have hcount := vertexConnectivity_mul_card_le_sum_attachDeg hconn hc2
  have hdeg_le : ∀ s ∈ S, attachDeg G S s ≤ κ + 1 := by
    intro s hs
    have hstar := star_le_largestInducedTreeSize_of_attachDeg (G := G) hs
    omega
  have hsum_le : ∑ s ∈ S, attachDeg G S s ≤ S.card * (κ + 1) := by
    calc ∑ s ∈ S, attachDeg G S s ≤ ∑ _s ∈ S, (κ + 1) := Finset.sum_le_sum hdeg_le
      _ = S.card * (κ + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hScard : S.card = 2 * κ := by
    have h1 : κ * (S.card + 2) ≤ S.card * (κ + 1) := by
      calc κ * (S.card + 2) ≤ κ * Nat.card (SubComp G S) := Nat.mul_le_mul_left κ hbad'
        _ ≤ ∑ s ∈ S, attachDeg G S s := hcount
        _ ≤ S.card * (κ + 1) := hsum_le
    have e1 : κ * (S.card + 2) = 2 * κ + S.card * κ := by ring
    have e2 : S.card * (κ + 1) = S.card + S.card * κ := by ring
    omega
  have hcard : Nat.card (SubComp G S) = 2 * κ + 2 := by
    apply le_antisymm _ (by omega)
    have h : κ * Nat.card (SubComp G S) ≤ κ * (2 * κ + 2) := by
      calc κ * Nat.card (SubComp G S) ≤ ∑ s ∈ S, attachDeg G S s := hcount
        _ ≤ S.card * (κ + 1) := hsum_le
        _ = κ * (2 * κ + 2) := by rw [hScard]; ring
    exact Nat.le_of_mul_le_mul_left h hκpos
  have hsum_eq : ∑ s ∈ S, attachDeg G S s = S.card * (κ + 1) := by
    apply le_antisymm hsum_le
    calc S.card * (κ + 1) = κ * (2 * κ + 2) := by rw [hScard]; ring
      _ = κ * Nat.card (SubComp G S) := by rw [hcard]
      _ ≤ ∑ s ∈ S, attachDeg G S s := hcount
  have hattach_eq : ∀ s ∈ S, attachDeg G S s = κ + 1 := by
    intro s hs
    by_contra h
    have hlt : attachDeg G S s < κ + 1 := by
      have := hdeg_le s hs
      omega
    have hlt_sum : ∑ t ∈ S, attachDeg G S t < ∑ _t ∈ S, (κ + 1) :=
      Finset.sum_lt_sum (fun t ht => hdeg_le t ht) ⟨s, hs, hlt⟩
    rw [hsum_eq, Finset.sum_const, smul_eq_mul] at hlt_sum
    exact absurd hlt_sum (lt_irrefl _)
  have hid : ∑ s ∈ S, attachDeg G S s = ∑ C : SubComp G S, (touchSet G S C).card := by
    calc ∑ s ∈ S, attachDeg G S s
        = ∑ s ∈ S, ∑ C : SubComp G S, (if touch G S s C then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro s _
            rw [attachDeg_eq_attachSet_card, attachSet, Finset.card_eq_sum_ones,
              Finset.sum_filter]
      _ = ∑ C : SubComp G S, ∑ s ∈ S, (if touch G S s C then 1 else 0) := Finset.sum_comm
      _ = ∑ C : SubComp G S, (touchSet G S C).card := by
            apply Finset.sum_congr rfl
            intro C _
            rw [touchSet, Finset.card_eq_sum_ones, Finset.sum_filter]
  have htouch_eq : ∀ C : SubComp G S, (touchSet G S C).card = κ := by
    intro C
    have hge : ∀ D : SubComp G S, κ ≤ (touchSet G S D).card :=
      fun D => vertexConnectivity_le_card_touchSet hconn hc2 D
    by_contra h
    have hlt : κ < (touchSet G S C).card := by
      have := hge C
      omega
    have hlt_sum : ∑ _D : SubComp G S, κ < ∑ D : SubComp G S, (touchSet G S D).card :=
      Finset.sum_lt_sum (fun D _ => hge D) ⟨C, Finset.mem_univ C, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card, hcard]
      at hlt_sum
    rw [← hid, hsum_eq] at hlt_sum
    rw [hScard] at hlt_sum
    have heq2 : (2 * κ + 2) * κ = (2 * κ) * (κ + 1) := by ring
    rw [heq2] at hlt_sum
    exact absurd hlt_sum (lt_irrefl _)
  exact ⟨hScard, by rwa [Fintype.card_eq_nat_card], hattach_eq, htouch_eq⟩

/-- **W8-Push, edge-in-component branch (Theorem 1, case of a crossing edge).**
Let `s ∈ S` touch a component `C` of `G - S` and let `x, y ∈ C` be adjacent with `s ~ x`
and `s` not adjacent to `y`.  If `s` touches at least `κ(G) + 1` components, then
`κ(G) + 3 ≤ tree(G)`.

This is the "10-line component-edge argument" of `c199_w8_push_report.md` §1.2: the star at
`s` with one representative in each of `κ` further components, plus `x` and the pendant `y`,
is an induced tree (a double star with centres `s`, `x`). -/
theorem conjecture199_of_touch_edge (G : SimpleGraph α) (S : Finset α) {s : α}
    {C : SubComp G S} (hs : s ∈ S) {x y : ↥((S : Set α)ᶜ)} (hxC : x ∈ C) (hyC : y ∈ C)
    (hxy : G.Adj (x : α) (y : α)) (hsx : G.Adj s (x : α)) (hsy : ¬ G.Adj s (y : α))
    (hd : vertexConnectivity G + 1 ≤ attachDeg G S s) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  set κ := vertexConnectivity G with hκ
  have hyS : (y : α) ∉ S := y.2
  have hCs : C ∈ attachSet G S s :=
    mem_attachSet.mpr (touch_of_adj_mem hxC hsx)
  have hcard_erase : κ ≤ ((attachSet G S s).erase C).card := by
    have h := hd
    rw [attachDeg_eq_attachSet_card] at h
    have h2 : ((attachSet G S s).erase C).card = (attachSet G S s).card - 1 :=
      Finset.card_erase_of_mem hCs
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_erase
  have hTattach : ∀ D ∈ T, D ∈ attachSet G S s :=
    fun D hD => Finset.mem_of_mem_erase (hTsub hD)
  have hCT : C ∉ T := by
    intro h
    exact Finset.notMem_erase C _ (hTsub h)
  let repC : SubComp G S → ↥((S : Set α)ᶜ) := fun D =>
    if h : touch G S s D then Classical.choose h else y
  let rep : SubComp G S → α := fun D => (repC D : α)
  have hrepC_mem : ∀ (D) (hD : D ∈ T), repC D ∈ D := by
    intro D hD
    have ht : touch G S s D := mem_attachSet.mp (hTattach D hD)
    simp only [repC, dif_pos ht]
    exact (Classical.choose_spec ht).1
  have hrep_adj : ∀ D ∈ T, G.Adj s (rep D) := by
    intro D hD
    have ht : touch G S s D := mem_attachSet.mp (hTattach D hD)
    simp only [rep, repC, dif_pos ht]
    exact (Classical.choose_spec ht).2
  have hrep_inj : ∀ D ∈ T, ∀ D' ∈ T, rep D = rep D' → D = D' := by
    intro D hD D' hD' heq
    have h1 : repC D ∈ D := hrepC_mem D hD
    have h2 : repC D ∈ D' := by
      have h := hrepC_mem D' hD'
      have hsub : repC D' = repC D := Subtype.ext heq.symm
      rwa [hsub] at h
    exact ConnectedComponent.eq_of_common_vertex h1 h2
  set L : Finset α := T.image rep with hL
  have hLcard : L.card = κ := by
    rw [hL, Finset.card_image_of_injOn (fun D hD D' hD' heq => hrep_inj D hD D' hD' heq),
      hTcard]
  have hLadj : ∀ z ∈ L, G.Adj s z := by
    intro z hz
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
    exact hrep_adj D hD
  have hLind : ∀ z ∈ L, ∀ z' ∈ L, z ≠ z' → ¬ G.Adj z z' := by
    intro z hz z' hz' hzz'
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp hz'
    have hDD' : D ≠ D' := fun h => hzz' (by rw [h])
    exact not_adj_of_mem_ne hDD' (hrepC_mem D hD) (hrepC_mem D' hD')
  have hLx : ∀ z ∈ L, ¬ G.Adj z (x : α) := by
    intro z hz
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
    have hDC : D ≠ C := by
      intro h
      exact hCT (h ▸ hD)
    exact not_adj_of_mem_ne hDC (hrepC_mem D hD) hxC
  have hLy : ∀ z ∈ L, ¬ G.Adj z (y : α) := by
    intro z hz
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
    have hDC : D ≠ C := by
      intro h
      exact hCT (h ▸ hD)
    exact not_adj_of_mem_ne hDC (hrepC_mem D hD) hyC
  have hLnotS : ∀ z ∈ L, z ∉ S := by
    intro z hz
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
    exact (repC D).2
  have hyL : (y : α) ∉ L := by
    intro h
    obtain ⟨D, hD, hDy⟩ := Finset.mem_image.mp h
    have hDeq : repC D = y := Subtype.ext hDy
    have hyD : y ∈ D := by
      have h := hrepC_mem D hD
      rwa [hDeq] at h
    have hCD : C = D := ConnectedComponent.eq_of_common_vertex hyC hyD
    exact hCT (hCD ▸ hD)
  have hxL : (x : α) ∉ L := by
    intro h
    obtain ⟨D, hD, hDx⟩ := Finset.mem_image.mp h
    have hxeq : repC D = x := Subtype.ext hDx
    have hxD : x ∈ D := by
      have h := hrepC_mem D hD
      rwa [hxeq] at h
    have hCD : C = D := ConnectedComponent.eq_of_common_vertex hxC hxD
    exact hCT (hCD ▸ hD)
  have hys : s ≠ (y : α) := fun h => hyS (h ▸ hs)
  have hds := double_star_le_largestInducedTreeSize G (u := s) (v := (x : α))
    (huv := hsx) (L := insert (y : α) L)
    (by
      intro h
      rw [Finset.mem_insert] at h
      rcases h with h | h
      · exact hys h
      · exact hLnotS s h hs)
    (by
      intro h
      rw [Finset.mem_insert] at h
      rcases h with h | h
      · exact hxy.ne h
      · exact hxL h)
    (by
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · constructor
        · exact fun h => (hsy h.symm).elim
        · exact fun h => (h hxy.symm).elim
      · exact ⟨fun _ => hLx z hz, fun _ => (hLadj z hz).symm⟩)
    (by
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact Or.inr hxy.symm
      · exact Or.inl (hLadj z hz).symm)
    (by
      intro z hz z' hz' hzz'
      rw [Finset.mem_insert] at hz hz'
      rcases hz with rfl | hz <;> rcases hz' with rfl | hz'
      · exact absurd rfl hzz'
      · exact fun h => hLy z' hz' h.symm
      · exact hLy z hz
      · exact hLind z hz z' hz' hzz')
  have hcard : (insert (y : α) L).card = κ + 1 := by
    rw [Finset.card_insert_of_notMem hyL, hLcard]
  omega

section TwoKappa

variable {G : SimpleGraph α} [Nontrivial α] {S : Finset α}

/-- In the tight case, every vertex of `S` is complete or anticomplete to every component
of `G - S`. -/
private lemma complete_or_isolated
    (hattach : ∀ s ∈ S, attachDeg G S s = vertexConnectivity G + 1)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2) :
    ∀ s, s ∈ S → ∀ C : SubComp G S,
      (∀ v : ↥((S : Set α)ᶜ), v ∈ C → G.Adj s (v : α)) ∨
      (∀ v : ↥((S : Set α)ᶜ), v ∈ C → ¬ G.Adj s (v : α)) := by
  classical
  intro s hs C
  have hcross : ∀ {x y : ↥((S : Set α)ᶜ)}, x ∈ C → y ∈ C → G.Adj (x : α) (y : α) →
      G.Adj s (x : α) → G.Adj s (y : α) := by
    intro x y hx hy hxy hsx
    by_contra hsy
    have hd : vertexConnectivity G + 1 ≤ attachDeg G S s := by
      rw [hattach s hs]
    have := conjecture199_of_touch_edge G S hs hx hy hxy hsx hsy hd
    omega
  by_cases hex : ∃ v ∈ C, G.Adj s (v : α)
  · left
    obtain ⟨v0, hv0C, hv0⟩ := hex
    have key : ∀ {u w : ↥((S : Set α)ᶜ)} (q : (G.induce ((S : Set α)ᶜ)).Walk u w),
        u ∈ C → G.Adj s (u : α) → G.Adj s (w : α) := by
      intro u w q
      induction q with
      | nil => intro _ h; exact h
      | cons h p ih =>
        intro hu hsu
        exact ih (C.mem_supp_of_adj_mem_supp hu h) (hcross hu (C.mem_supp_of_adj_mem_supp hu h) h hsu)
    intro v hvC
    exact key (C.reachable_of_mem_supp hv0C hvC).some hv0C hv0
  · right
    exact fun v hv hv' => hex ⟨v, hv, hv'⟩

/-- Bridge (tight case): for `s ∈ S` and `v ∉ S`, `s ~ v` iff the component of `v` is
attached to `s`. -/
private lemma adj_iff_mem_attachSet
    (hci : ∀ s, s ∈ S → ∀ C : SubComp G S,
      (∀ v : ↥((S : Set α)ᶜ), v ∈ C → G.Adj s (v : α)) ∨
      (∀ v : ↥((S : Set α)ᶜ), v ∈ C → ¬ G.Adj s (v : α)))
    {s : α} (hs : s ∈ S) (v : ↥((S : Set α)ᶜ)) :
    G.Adj s (v : α) ↔ (G.induce ((S : Set α)ᶜ)).connectedComponentMk v ∈ attachSet G S s := by
  classical
  constructor
  · intro h
    exact mem_attachSet.mpr (touch_of_adj_mem ConnectedComponent.connectedComponentMk_mem h)
  · intro h
    rcases hci s hs ((G.induce ((S : Set α)ᶜ)).connectedComponentMk v) with hc | ha
    · exact hc v ConnectedComponent.connectedComponentMk_mem
    · exfalso
      obtain ⟨x, hx, hsx⟩ := mem_attachSet.mp h
      exact ha x hx hsx

/-- The path `s - a - x` with pendant leaves attached to `s` or `x` is an induced tree:
`3 + |L| ≤ tree(G)`. -/
lemma path_leaves_le_largestInducedTreeSize (G : SimpleGraph α) {s a x : α}
    (hsa : G.Adj s a) (hax : G.Adj a x) (hnxs : ¬ G.Adj s x) (hsx : s ≠ x)
    (L : Finset α) (hsL : s ∉ L) (hxL : x ∉ L) (haL : a ∉ L)
    (hne : ∀ y ∈ L, (G.Adj y s ↔ ¬ G.Adj y x))
    (hsome : ∀ y ∈ L, G.Adj y s ∨ G.Adj y x)
    (hnota : ∀ y ∈ L, ¬ G.Adj y a)
    (hind : ∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ G.Adj y z) :
    3 + L.card ≤ largestInducedTreeSize G := by
  classical
  have key : ∀ L : Finset α, s ∉ L → x ∉ L → a ∉ L →
      (∀ y ∈ L, (G.Adj y s ↔ ¬ G.Adj y x)) →
      (∀ y ∈ L, G.Adj y s ∨ G.Adj y x) →
      (∀ y ∈ L, ¬ G.Adj y a) →
      (∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ G.Adj y z) →
      (G.induce ((({s, a, x} : Finset α) ∪ L : Finset α) : Set α)).IsTree := by
    intro L
    induction L using Finset.induction_on with
    | empty =>
      intro _ _ _ _ _ _ _
      rw [Finset.union_empty]
      have hbase : (G.induce (({s, a} : Finset α) : Set α)).IsTree := by
        rw [Finset.coe_insert, Finset.coe_singleton]
        exact induced_pair_isTree G hsa
      have hxnot : x ∉ ({s, a} : Finset α) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hsx h.symm, hax.ne.symm⟩
      have hstep := isTree_insert_leaf G hbase hxnot (t := a) (by simp) hax.symm
        (fun w hw hxw => by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact absurd hxw.symm hnxs
          · rw [Finset.mem_singleton] at hw'
            exact hw')
      have hset : ({s, a, x} : Finset α) = insert x ({s, a} : Finset α) := by
        ext w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rwa [hset]
    | insert y L hy ih =>
      intro hsL hxL haL hneL hsomeL hnotaL hindL
      have hsL' : s ∉ L := fun h => hsL (Finset.mem_insert_of_mem h)
      have hxL' : x ∉ L := fun h => hxL (Finset.mem_insert_of_mem h)
      have haL' : a ∉ L := fun h => haL (Finset.mem_insert_of_mem h)
      have hneL' : ∀ z ∈ L, (G.Adj z s ↔ ¬ G.Adj z x) :=
        fun z hz => hneL z (Finset.mem_insert_of_mem hz)
      have hsomeL' : ∀ z ∈ L, G.Adj z s ∨ G.Adj z x :=
        fun z hz => hsomeL z (Finset.mem_insert_of_mem hz)
      have hnotaL' : ∀ z ∈ L, ¬ G.Adj z a :=
        fun z hz => hnotaL z (Finset.mem_insert_of_mem hz)
      have hindL' : ∀ z ∈ L, ∀ w ∈ L, z ≠ w → ¬ G.Adj z w :=
        fun z hz w hw => hindL z (Finset.mem_insert_of_mem hz) w (Finset.mem_insert_of_mem hw)
      have hT := ih hsL' hxL' haL' hneL' hsomeL' hnotaL' hindL'
      have hy_not : y ∉ ({s, a, x} : Finset α) ∪ L := by
        intro h
        rcases Finset.mem_union.mp h with h' | h'
        · rcases Finset.mem_insert.mp h' with h'' | h''
          · rw [h''] at hsL
            exact hsL (Finset.mem_insert_self s L)
          rcases Finset.mem_insert.mp h'' with h'' | h''
          · rw [h''] at haL
            exact haL (Finset.mem_insert_self a L)
          · rw [Finset.mem_singleton] at h''
            rw [h''] at hxL
            exact hxL (Finset.mem_insert_self x L)
        · exact hy h'
      have hset : ({s, a, x} : Finset α) ∪ insert y L = insert y (({s, a, x} : Finset α) ∪ L) :=
        Finset.union_insert y _ _
      rcases hsomeL y (Finset.mem_insert_self y L) with hys | hyx
      · have hstep := isTree_insert_leaf G hT hy_not (t := s) (by simp) hys
          (fun w hw hyw => by
            rcases Finset.mem_union.mp hw with hw' | hw'
            · rcases Finset.mem_insert.mp hw' with rfl | hw''
              · rfl
              rcases Finset.mem_insert.mp hw'' with h'' | h''
              · subst h''
                exact absurd hyw (hnotaL y (Finset.mem_insert_self y L))
              · rw [Finset.mem_singleton] at h''
                subst h''
                exact absurd hyw ((hneL y (Finset.mem_insert_self y L)).mp hys)
            · exact absurd hyw
                (hindL y (Finset.mem_insert_self y L) w (Finset.mem_insert_of_mem hw')
                  (fun h => hy (h ▸ hw'))))
        rw [hset]
        exact hstep
      · have hstep := isTree_insert_leaf G hT hy_not (t := x) (by simp) hyx
          (fun w hw hyw => by
            rcases Finset.mem_union.mp hw with hw' | hw'
            · rcases Finset.mem_insert.mp hw' with rfl | hw''
              · exact absurd hyx ((hneL y (Finset.mem_insert_self y L)).mp hyw)
              rcases Finset.mem_insert.mp hw'' with h'' | h''
              · subst h''
                exact absurd hyw (hnotaL y (Finset.mem_insert_self y L))
              · rw [Finset.mem_singleton] at h''
                exact h''
            · exact absurd hyw
                (hindL y (Finset.mem_insert_self y L) w (Finset.mem_insert_of_mem hw')
                  (fun h => hy (h ▸ hw'))))
        rw [hset]
        exact hstep
  have hT := key L hsL hxL haL hne hsome hnota hind
  have hcard : ((({s, a, x} : Finset α) ∪ L : Finset α)).card = 3 + L.card := by
    have hdisj : Disjoint ({s, a, x} : Finset α) L := by
      rw [Finset.disjoint_left]
      intro z hz hzL
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hsL hzL
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact haL hzL
      · rw [Finset.mem_singleton] at hz
        exact hxL (hz ▸ hzL)
    have h3 : ({s, a, x} : Finset α).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨s, a, x, hsa.ne, hsx, hax.ne, rfl⟩
    rw [Finset.card_union_of_disjoint hdisj, h3]
  have := le_largestInducedTreeSize G hT
  omega

/-- Pair bound in the tight case: for `s ≠ x` in `S`, a positive common attachment forces
`2κ + 2 ≤ 2m` (doubled form of `m ≥ ⌈(κ+2)/2⌉`). -/
private lemma pair_bound
    [DecidableEq (SubComp G S)]
    (hci : ∀ s, s ∈ S → ∀ C : SubComp G S,
      (∀ v : ↥((S : Set α)ᶜ), v ∈ C → G.Adj s (v : α)) ∨
      (∀ v : ↥((S : Set α)ᶜ), v ∈ C → ¬ G.Adj s (v : α)))
    (hcardS : ∀ t ∈ S, (attachSet G S t).card = vertexConnectivity G + 1)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {s x : α} (hs : s ∈ S) (hx : x ∈ S) (hsx : s ≠ x) :
    (G.Adj s x → 2 + 2 * (vertexConnectivity G + 1 - (attachSet G S s ∩ attachSet G S x).card)
        ≤ largestInducedTreeSize G) ∧
    (0 < (attachSet G S s ∩ attachSet G S x).card →
      vertexConnectivity G + 2 ≤ 2 * (attachSet G S s ∩ attachSet G S x).card) := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  let rep : SubComp G S → ↥((S : Set α)ᶜ) := fun C => Classical.choose C.nonempty_supp
  have hrep : ∀ C, rep C ∈ C := fun C => Classical.choose_spec C.nonempty_supp
  have hrep_inj : Function.Injective rep := by
    intro C C' h
    refine ConnectedComponent.eq_of_common_vertex (hrep C) ?_
    rw [h]
    exact hrep C'
  -- completeness on attached components
  have hcompl : ∀ (t : α), t ∈ S → ∀ D, D ∈ attachSet G S t →
      ∀ v : ↥((S : Set α)ᶜ), v ∈ D → G.Adj t (v : α) := by
    intro t ht D hD v hv
    rcases hci t ht D with hc | ha
    · exact hc v hv
    · obtain ⟨w, hw, htw⟩ := mem_attachSet.mp hD
      exact absurd htw (ha w hw)
  -- no adjacency into non-attached components
  have hnotadj : ∀ (t : α), t ∈ S → ∀ D, D ∉ attachSet G S t →
      ∀ v : ↥((S : Set α)ᶜ), v ∈ D → ¬ G.Adj t (v : α) := by
    intro t _ D hD v hv hadj
    exact hD (mem_attachSet.mpr (touch_of_adj_mem hv hadj))
  set Ts : Finset ↥((S : Set α)ᶜ) := (attachSet G S s).image rep with hTs_def
  set Tx : Finset ↥((S : Set α)ᶜ) := (attachSet G S x).image rep with hTx_def
  have hTs_card : Ts.card = vertexConnectivity G + 1 := by
    rw [hTs_def, Finset.card_image_of_injOn (fun a _ b _ h => hrep_inj h), hcardS s hs]
  have hTx_card : Tx.card = vertexConnectivity G + 1 := by
    rw [hTx_def, Finset.card_image_of_injOn (fun a _ b _ h => hrep_inj h), hcardS x hx]
  have hTsx : Ts ∩ Tx = ((attachSet G S s) ∩ (attachSet G S x)).image rep := by
    ext y
    rw [Finset.mem_inter, hTs_def, hTx_def, Finset.mem_image, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨D, hD, hDy⟩, ⟨D', hD', hD'y⟩⟩
      have hDD' : D = D' := hrep_inj (hDy.trans hD'y.symm)
      subst hDD'
      exact ⟨D, Finset.mem_inter.mpr ⟨hD, hD'⟩, hDy⟩
    · rintro ⟨D, hD, rfl⟩
      exact ⟨⟨D, (Finset.mem_inter.mp hD).1, rfl⟩, ⟨D, (Finset.mem_inter.mp hD).2, rfl⟩⟩
  have hTsx_card : (Ts ∩ Tx).card = (attachSet G S s ∩ attachSet G S x).card := by
    rw [hTsx, Finset.card_image_of_injOn (fun a _ b _ h => hrep_inj h)]
  set L : Finset ↥((S : Set α)ᶜ) := (Ts \ Tx) ∪ (Tx \ Ts) with hL_def
  have hL_card : L.card =
      2 * (vertexConnectivity G + 1 - (attachSet G S s ∩ attachSet G S x).card) := by
    have hcard_inter_comm : (Tx ∩ Ts).card = (Ts ∩ Tx).card := by rw [Finset.inter_comm]
    have h1 : (Ts \ Tx).card = vertexConnectivity G + 1 - (attachSet G S s ∩ attachSet G S x).card := by
      rw [Finset.card_sdiff, hTs_card, hcard_inter_comm, hTsx_card]
    have h2 : (Tx \ Ts).card = vertexConnectivity G + 1 - (attachSet G S s ∩ attachSet G S x).card := by
      rw [Finset.card_sdiff, hTx_card, hTsx_card]
    rw [hL_def, Finset.card_union_of_disjoint]
    · rw [h1, h2]
      ring
    · rw [Finset.disjoint_left]
      intro y hy hy'
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hy').1
  have hmem_L : ∀ {v : ↥((S : Set α)ᶜ)}, v ∈ L →
      (∃ D, D ∈ attachSet G S s ∧ D ∉ attachSet G S x ∧ rep D = v) ∨
      (∃ D, D ∈ attachSet G S x ∧ D ∉ attachSet G S s ∧ rep D = v) := by
    intro v hv
    rw [hL_def, Finset.mem_union] at hv
    rcases hv with hv | hv
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h1
      exact Or.inl ⟨D, hD, fun h => h2 (Finset.mem_image.mpr ⟨D, h, rfl⟩), rfl⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h1
      exact Or.inr ⟨D, hD, fun h => h2 (Finset.mem_image.mpr ⟨D, h, rfl⟩), rfl⟩
  have hL_adj : ∀ v ∈ L, (G.Adj (v : α) s ↔ ¬ G.Adj (v : α) x) := by
    intro v hv
    rcases hmem_L hv with ⟨D, hDs, hDx, rfl⟩ | ⟨D, hDx, hDs, rfl⟩
    · refine ⟨fun _ h' => hnotadj x hx D hDx _ (hrep D) h'.symm,
        fun _ => (hcompl s hs D hDs _ (hrep D)).symm⟩
    · refine ⟨fun h _ => hnotadj s hs D hDs _ (hrep D) h.symm,
        fun h => absurd (hcompl x hx D hDx _ (hrep D)) (fun hh => h hh.symm)⟩
  have hL_some : ∀ v ∈ L, G.Adj (v : α) s ∨ G.Adj (v : α) x := by
    intro v hv
    rcases hmem_L hv with ⟨D, hDs, -, rfl⟩ | ⟨D, hDx, -, rfl⟩
    · exact Or.inl (hcompl s hs D hDs _ (hrep D)).symm
    · exact Or.inr (hcompl x hx D hDx _ (hrep D)).symm
  have hL_ind : ∀ v ∈ L, ∀ w ∈ L, v ≠ w → ¬ G.Adj (v : α) (w : α) := by
    intro v hv w hw hvw
    rcases hmem_L hv with ⟨D, -, -, rfl⟩ | ⟨D, -, -, rfl⟩ <;>
      rcases hmem_L hw with ⟨D', -, -, rfl⟩ | ⟨D', -, -, rfl⟩
    all_goals
      exact not_adj_of_mem_ne (fun h => hvw (congrArg rep h)) (hrep D) (hrep D')
  have hLimg_card : (L.image Subtype.val).card = L.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hds : ∀ (_huv : G.Adj s x), 2 + 2 * (vertexConnectivity G + 1 -
      (attachSet G S s ∩ attachSet G S x).card) ≤ largestInducedTreeSize G := by
    intro huv
    have h := double_star_le_largestInducedTreeSize G huv (L.image Subtype.val)
      (fun h => by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
        exact v.2 hs)
      (fun h => by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
        exact v.2 hx)
      (fun y hy => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        exact hL_adj v hv)
      (fun y hy => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        exact hL_some v hv)
      (fun y hy z hz hyz => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        exact hL_ind v hv w hw (fun h => hyz (by rw [h])))
    rw [hLimg_card, hL_card] at h
    exact h
  constructor
  · exact hds
  · -- positive intersection: `2κ + 2 ≤ 2m`
    intro hm
    rcases em (G.Adj s x) with huv | hnuv
    · have := hds huv
      omega
    -- non-adjacent pair: path with leaves
    have hm1 : 1 ≤ (attachSet G S s ∩ attachSet G S x).card := by omega
    obtain ⟨D0, hD0⟩ := Finset.card_pos.mp (by omega : 0 < (attachSet G S s ∩ attachSet G S x).card)
    have hD0s : D0 ∈ attachSet G S s := (Finset.mem_inter.mp hD0).1
    have hD0x : D0 ∈ attachSet G S x := (Finset.mem_inter.mp hD0).2
    have hsa : G.Adj s ((rep D0 : ↥((S : Set α)ᶜ)) : α) := hcompl s hs D0 hD0s _ (hrep D0)
    have hax : G.Adj ((rep D0 : ↥((S : Set α)ᶜ)) : α) x :=
      (hcompl x hx D0 hD0x _ (hrep D0)).symm
    have hne' : ∀ y ∈ L, y ≠ rep D0 := by
      intro y hy hyeq
      rcases hmem_L hy with ⟨D, -, hDx, hDy⟩ | ⟨D, hDx, hDs, hDy⟩
      · have hDD0 : D = D0 := hrep_inj (hDy.trans hyeq)
        exact hDx (hDD0 ▸ hD0x)
      · have hDD0 : D = D0 := hrep_inj (hDy.trans hyeq)
        exact hDs (hDD0 ▸ hD0s)
    have hnota : ∀ y ∈ L.image Subtype.val, ¬ G.Adj y ((rep D0 : ↥((S : Set α)ᶜ)) : α) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have hne0 : v ≠ rep D0 := hne' v hv
      rcases hmem_L hv with ⟨D, -, -, hDv⟩ | ⟨D, -, -, hDv⟩
      · have hDD0 : D ≠ D0 := fun h => hne0 (by rw [← hDv, h])
        rw [← hDv]
        exact not_adj_of_mem_ne hDD0 (hrep D) (hrep D0)
      · have hDD0 : D ≠ D0 := fun h => hne0 (by rw [← hDv, h])
        rw [← hDv]
        exact not_adj_of_mem_ne hDD0 (hrep D) (hrep D0)
    have hpl := path_leaves_le_largestInducedTreeSize G hsa hax hnuv hsx (L.image Subtype.val)
      (fun h => by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
        exact v.2 hs)
      (fun h => by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
        exact v.2 hx)
      (fun h => by
        obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp h
        exact hne' v hv (Subtype.ext hveq))
      (fun y hy => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        exact hL_adj v hv)
      (fun y hy => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        exact hL_some v hv)
      hnota
      (fun y hy z hz hyz => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        exact hL_ind v hv w hw (fun h => hyz (by rw [h])))
    rw [hLimg_card, hL_card] at hpl
    omega

/-- Full double count of common attachments: `Σ_{s,x ∈ S} m(s,x) = c(G-S) · κ²`. -/
private lemma sum_attachSet_inter [DecidableEq (SubComp G S)]
    (htouch : ∀ C : SubComp G S, (touchSet G S C).card = vertexConnectivity G) :
    ∑ s ∈ S, ∑ x ∈ S, (attachSet G S s ∩ attachSet G S x).card
      = Nat.card (SubComp G S) * (vertexConnectivity G * vertexConnectivity G) := by
  classical
  have hsum_g : ∀ C : SubComp G S,
      ∑ s ∈ S, (if touch G S s C then 1 else 0) = vertexConnectivity G := by
    intro C
    rw [← htouch C, touchSet, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hstep : ∀ s x : α, (attachSet G S s ∩ attachSet G S x).card
      = ∑ C : SubComp G S,
        (if touch G S s C then 1 else 0) * (if touch G S x C then 1 else 0) := by
    intro s x
    have h1 : (attachSet G S s ∩ attachSet G S x).card
        = ∑ C : SubComp G S, if C ∈ attachSet G S s ∩ attachSet G S x then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      congr 1
      ext C
      simp
    rw [h1]
    apply Finset.sum_congr rfl
    intro C _
    by_cases h2 : touch G S s C <;> by_cases h3 : touch G S x C <;>
      simp [h2, h3, mem_attachSet]
  simp_rw [hstep]
  calc ∑ s ∈ S, ∑ x ∈ S, ∑ C : SubComp G S,
        (if touch G S s C then 1 else 0) * (if touch G S x C then 1 else 0)
      = ∑ s ∈ S, ∑ C : SubComp G S, ∑ x ∈ S,
          (if touch G S s C then 1 else 0) * (if touch G S x C then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        exact Finset.sum_comm
    _ = ∑ C : SubComp G S, ∑ s ∈ S, ∑ x ∈ S,
          (if touch G S s C then 1 else 0) * (if touch G S x C then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ C : SubComp G S, vertexConnectivity G * vertexConnectivity G := by
        apply Finset.sum_congr rfl
        intro C _
        have h : ∑ s ∈ S, ∑ x ∈ S,
              (if touch G S s C then 1 else 0) * (if touch G S x C then 1 else 0)
            = (∑ s ∈ S, (if touch G S s C then 1 else 0)) *
              (∑ x ∈ S, (if touch G S x C then 1 else 0)) := by
          rw [Finset.sum_mul_sum]
        rw [h, hsum_g C]
    _ = Nat.card (SubComp G S) * (vertexConnectivity G * vertexConnectivity G) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]

/-- In the tight case, a non-adjacent pair of `S` with disjoint attached component sets
witnesses disconnection of `G` (the W9-Sk separation argument). -/
private lemma not_connected_of_tight [DecidableEq (SubComp G S)]
    (hScard : S.card = 2 * vertexConnectivity G)
    (hc : Nat.card (SubComp G S) = 2 * vertexConnectivity G + 2)
    (hcardS : ∀ t ∈ S, (attachSet G S t).card = vertexConnectivity G + 1)
    (hci : ∀ s, s ∈ S → ∀ C : SubComp G S,
      (∀ v : ↥((S : Set α)ᶜ), v ∈ C → G.Adj s (v : α)) ∨
      (∀ v : ↥((S : Set α)ᶜ), v ∈ C → ¬ G.Adj s (v : α)))
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {s x : α} (hs : s ∈ S) (hx : x ∈ S) (hsx : s ≠ x) (hnadj : ¬ G.Adj s x)
    (hdisj : Disjoint (attachSet G S s) (attachSet G S x)) :
    ¬ G.Connected := by
  classical
  have hAcard : (attachSet G S s).card = vertexConnectivity G + 1 := hcardS s hs
  have hBcard : (attachSet G S x).card = vertexConnectivity G + 1 := hcardS x hx
  have hAB : (attachSet G S s) ∩ (attachSet G S x) = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp hdisj
  have hBA : (attachSet G S x) ∩ (attachSet G S s) = ∅ := by
    rw [Finset.inter_comm]; exact hAB
  have hunion : attachSet G S s ∪ attachSet G S x = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard,
      Fintype.card_eq_nat_card, hc]
    ring
  -- each `y ∈ S` meets `A` and `B` in complementary counts
  have hpartition : ∀ y ∈ S,
      (attachSet G S y ∩ attachSet G S s).card
        + (attachSet G S y ∩ attachSet G S x).card = vertexConnectivity G + 1 := by
    intro y hy
    have hdisj' : Disjoint (attachSet G S y ∩ attachSet G S s)
        (attachSet G S y ∩ attachSet G S x) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz').2
    have h := Finset.card_union_of_disjoint hdisj'
    rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ, hcardS y hy] at h
    exact h.symm
  -- classification: the `A`-count is `0` or maximal
  have hclaim : ∀ y ∈ S, (attachSet G S y ∩ attachSet G S s).card = 0 ∨
      (attachSet G S y ∩ attachSet G S s).card = vertexConnectivity G + 1 := by
    intro y hy
    by_contra h
    push Not at h
    obtain ⟨hpos, hne⟩ := h
    have hle : (attachSet G S y ∩ attachSet G S s).card ≤ vertexConnectivity G + 1 := by
      have := Finset.card_le_card
        (Finset.inter_subset_right : attachSet G S y ∩ attachSet G S s ⊆ attachSet G S s)
      rwa [hAcard] at this
    have hlt : (attachSet G S y ∩ attachSet G S s).card < vertexConnectivity G + 1 :=
      lt_of_le_of_ne hle hne
    have hposB : 0 < (attachSet G S y ∩ attachSet G S x).card := by
      have := hpartition y hy
      omega
    have hys : y ≠ s := by
      intro h
      rw [h] at hlt
      rw [Finset.inter_self, hAcard] at hlt
      omega
    have hyx : y ≠ x := by
      intro h
      rw [h] at hpos
      rw [hBA] at hpos
      simp at hpos
    have hpos' : 0 < (attachSet G S y ∩ attachSet G S s).card := Nat.pos_of_ne_zero hpos
    have h1 := (pair_bound hci hcardS htree hy hs hys).2 hpos'
    have h2 := (pair_bound hci hcardS htree hy hx hyx).2 hposB
    have hsum := hpartition y hy
    omega
  -- the two sides
  set P := S.filter (fun y => (attachSet G S y ∩ attachSet G S s).card = vertexConnectivity G + 1)
    with hP
  set Q := S.filter (fun y => (attachSet G S y ∩ attachSet G S s).card = 0) with hQ
  have hcover : ∀ y ∈ S, y ∈ P ∨ y ∈ Q := by
    intro y hy
    rcases hclaim y hy with h | h
    · exact Or.inr (Finset.mem_filter.mpr ⟨hy, h⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hy, h⟩)
  have hPs : s ∈ P :=
    Finset.mem_filter.mpr ⟨hs, by rw [Finset.inter_self]; exact hAcard⟩
  have hQx : x ∈ Q := Finset.mem_filter.mpr ⟨hx, by rw [hBA]; simp⟩
  -- attached components on each side
  have hP_attach : ∀ y ∈ P, attachSet G S y = attachSet G S s := by
    intro y hy
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hcard : (attachSet G S y ∩ attachSet G S s).card = (attachSet G S s).card := by
      rw [(Finset.mem_filter.mp hy).2, hAcard]
    have hsub : attachSet G S s ⊆ attachSet G S y := by
      have h : attachSet G S y ∩ attachSet G S s = attachSet G S s :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_of_eq hcard.symm)
      rw [← h]
      exact Finset.inter_subset_left
    refine Finset.Subset.antisymm ?_ hsub
    intro z hz
    have hz' : z ∈ attachSet G S s ∪ attachSet G S x := by rw [hunion]; exact Finset.mem_univ z
    rcases Finset.mem_union.mp hz' with h | h
    · exact h
    · exfalso
      have hzA : z ∉ attachSet G S s := fun h' => Finset.disjoint_left.mp hdisj h' h
      have hle : (insert z (attachSet G S s)).card ≤ (attachSet G S y).card := by
        apply Finset.card_le_card
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hz
        · exact hsub hw
      rw [Finset.card_insert_of_notMem hzA, hAcard, hcardS y hyS] at hle
      omega
  have hQ_attach : ∀ y ∈ Q, attachSet G S y = attachSet G S x := by
    intro y hy
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hcard : (attachSet G S y ∩ attachSet G S s).card = 0 := (Finset.mem_filter.mp hy).2
    have hsub : attachSet G S y ⊆ attachSet G S x := by
      intro z hz
      have hz' : z ∈ attachSet G S s ∪ attachSet G S x := by rw [hunion]; exact Finset.mem_univ z
      rcases Finset.mem_union.mp hz' with h | h
      · exfalso
        have hzA : z ∈ attachSet G S y ∩ attachSet G S s := Finset.mem_inter.mpr ⟨hz, h⟩
        have hpos : 0 < (attachSet G S y ∩ attachSet G S s).card :=
          Finset.card_pos.mpr ⟨z, hzA⟩
        omega
      · exact h
    have heq : attachSet G S y = attachSet G S x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hBcard, hcardS y hyS])
    rw [heq]
  -- no edge between `P` and `Q`
  have hnoPQ : ∀ y ∈ P, ∀ z ∈ Q, ¬ G.Adj y z := by
    intro y hy z hz hyz
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
    have h := (pair_bound hci hcardS htree hyS hzS hyz.ne).1 hyz
    have hm0 : (attachSet G S y ∩ attachSet G S z).card = 0 := by
      rw [hP_attach y hy, hQ_attach z hz, hAB]
      simp
    rw [hm0] at h
    omega
  -- the separated set
  set VB : Set α := {v | (v ∈ S ∧ v ∈ Q) ∨
    (∃ (hv : v ∉ S) (D : SubComp G S), D ∈ attachSet G S x ∧ (⟨v, hv⟩ : ↥((S : Set α)ᶜ)) ∈ D)}
    with hVB
  have hne : VB.Nonempty := ⟨x, Or.inl ⟨hx, hQx⟩⟩
  have hproper : ∃ y, y ∉ VB := by
    refine ⟨s, ?_⟩
    intro h
    rcases h with ⟨-, hsQ⟩ | ⟨hsS, -⟩
    · have h0 : (attachSet G S s ∩ attachSet G S s).card = 0 :=
        (Finset.mem_filter.mp hsQ).2
      rw [Finset.inter_self, hAcard] at h0
      omega
    · exact hsS hs
  have hclosed : ∀ a ∈ VB, ∀ b, G.Adj a b → b ∈ VB := by
    intro a ha b hab
    rw [hVB] at ha ⊢
    rcases ha with ⟨haS, haQ⟩ | ⟨haS, D, hDB, haD⟩
    · -- `a ∈ Q`: neighbours in `S` are in `Q`, neighbours outside are in `B`-components
      have hQattach : attachSet G S a = attachSet G S x := hQ_attach a haQ
      by_cases hbS : b ∈ S
      · left
        refine ⟨hbS, ?_⟩
        by_contra hbP
        exact hnoPQ b (Or.resolve_right (hcover b hbS) hbP) a haQ hab.symm
      · right
        refine ⟨hbS, _, ?_, ConnectedComponent.connectedComponentMk_mem⟩
        rw [← hQattach]
        exact mem_attachSet.mpr (touch_of_adj_mem
          ConnectedComponent.connectedComponentMk_mem hab)
    · -- `a` in a `B`-component
      by_cases hbS : b ∈ S
      · left
        refine ⟨hbS, ?_⟩
        have hDattach : D ∈ attachSet G S b :=
          mem_attachSet.mpr (touch_of_adj_mem haD hab.symm)
        have hposB : 0 < (attachSet G S b ∩ attachSet G S x).card :=
          Finset.card_pos.mpr ⟨D, Finset.mem_inter.mpr ⟨hDattach, hDB⟩⟩
        rcases hclaim b hbS with h0 | htop
        · exact Finset.mem_filter.mpr ⟨hbS, h0⟩
        · exfalso
          have hbP : b ∈ P := Finset.mem_filter.mpr ⟨hbS, htop⟩
          rw [hP_attach b hbP] at hDattach
          exact Finset.disjoint_left.mp hdisj hDattach hDB
      · right
        exact ⟨hbS, D, hDB, D.mem_supp_of_adj_mem_supp haD hab⟩
  exact w7_not_connected_of_closed hclosed hne hproper

/-- **W9-Sk Theorem 4, wall form.** If `S` is a separator with `|S| ≤ 2κ` and
`c(G - S) ≥ |S| + 2`, then `tree(G) ≥ κ + 3`. -/
theorem conjecture199_of_non_tough_sep_le_two_kappa (G : SimpleGraph α)
    (hconn : G.Connected) (S : Finset α)
    (hS : S.card ≤ 2 * vertexConnectivity G)
    (hbad : S.card + 2 ≤ Fintype.card (SubComp G S)) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  classical
  set κ := vertexConnectivity G with hκ
  have hκpos : 0 < κ := vertexConnectivity_pos_of_connected hconn
  have hbadN : S.card + 2 ≤ Nat.card (SubComp G S) := by
    rw [← Fintype.card_eq_nat_card]
    exact hbad
  by_cases hsmall : S.card ≤ 2 * κ - 1
  · exact conjecture199_of_non_tough_small_sep G hconn S (by omega)
      (by rw [Fintype.card_eq_nat_card]; exact hbadN)
  by_cases hmany : 2 * κ + 3 ≤ Nat.card (SubComp G S)
  · exact conjecture199_of_many_components G hconn S (by omega)
      (by rw [Fintype.card_eq_nat_card]; exact hmany)
  have hScard : S.card = 2 * κ := by omega
  have hcNat : Nat.card (SubComp G S) = 2 * κ + 2 := by omega
  by_contra hcon
  push Not at hcon
  have htree : largestInducedTreeSize G ≤ κ + 2 := by omega
  obtain ⟨-, -, hattach, htouch⟩ :=
    tight_of_sep_card_le_two_mul_kappa G hconn S (by omega)
      (by rw [Fintype.card_eq_nat_card]; exact hbadN) (by omega)
  have hattach' : ∀ s ∈ S, attachDeg G S s = κ + 1 := by
    intro s hs
    have := hattach s hs
    omega
  have htouch' : ∀ C : SubComp G S, (touchSet G S C).card = κ := by
    intro C
    have := htouch C
    omega
  have hcardS : ∀ t ∈ S, (attachSet G S t).card = κ + 1 := by
    intro t ht
    have := hattach' t ht
    rwa [attachDeg_eq_attachSet_card] at this
  have hci := complete_or_isolated (G := G) (S := S) hattach' htree
  -- some pair has empty common attachment
  have hnotall : ¬ ∀ s ∈ S, ∀ x ∈ S, 0 < (attachSet G S s ∩ attachSet G S x).card := by
    intro hall
    have hsum := sum_attachSet_inter (G := G) (S := S) htouch'
    have hpoint : ∀ s ∈ S, ∀ x ∈ S,
        κ + 2 ≤ 2 * (attachSet G S s ∩ attachSet G S x).card := by
      intro s hs x hx
      rcases eq_or_ne s x with rfl | hsx
      · rw [Finset.inter_self, hcardS s hs]
        omega
      · exact (pair_bound hci hcardS htree hs hx hsx).2 (hall s hs x hx)
    have h1 : S.card * (S.card * (κ + 2)) ≤
        ∑ s ∈ S, ∑ x ∈ S, (2 * (attachSet G S s ∩ attachSet G S x).card) := by
      have h2 : ∑ s ∈ S, ∑ x ∈ S, (κ + 2) = S.card * (S.card * (κ + 2)) := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [smul_eq_mul, Finset.card_univ]  -- hmm
      rw [← h2]
      apply Finset.sum_le_sum
      intro s hs
      apply Finset.sum_le_sum
      intro x hx
      exact hpoint s hs x hx
    have h3 : ∑ s ∈ S, ∑ x ∈ S, (2 * (attachSet G S s ∩ attachSet G S x).card)
        = 2 * (Nat.card (SubComp G S) * (κ * κ)) := by
      rw [← hsum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
    rw [h3, hcNat] at h1
    have h4 : 4 * (κ * κ) * (κ + 2) ≤ 4 * (κ * κ) * (κ + 1) := by
      calc 4 * (κ * κ) * (κ + 2) = S.card * (S.card * (κ + 2)) := by
            rw [hScard]; ring
        _ ≤ 2 * ((2 * κ + 2) * (κ * κ)) := h1
        _ = 4 * (κ * κ) * (κ + 1) := by ring
    have hpos : 0 < 4 * (κ * κ) := by
      have := Nat.mul_pos hκpos hκpos
      omega
    have := Nat.le_of_mul_le_mul_left h4 hpos
    omega
  -- extract the zero pair
  have hexists : ∃ s ∈ S, ∃ x ∈ S, (attachSet G S s ∩ attachSet G S x).card = 0 := by
    by_contra h
    push Not at h
    exact hnotall (fun s hs x hx => Nat.pos_of_ne_zero (h s hs x hx))
  obtain ⟨s, hs, x, hx, hm0⟩ := hexists
  have hsx : s ≠ x := by
    rintro rfl
    rw [Finset.inter_self, hcardS s hs] at hm0
    omega
  have hdisj : Disjoint (attachSet G S s) (attachSet G S x) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.card_eq_zero.mp hm0
  have hnadj : ¬ G.Adj s x := by
    intro huv
    have := (pair_bound hci hcardS htree hs hx hsx).1 huv
    rw [hm0] at this
    omega
  exact not_connected_of_tight hScard hcNat hcardS hci htree hs hx hsx hnadj hdisj hconn

/-- **W9-Sk Theorem 4, statement form.** -/
theorem conjecture199Statement_of_non_tough_sep_le_two_kappa (G : SimpleGraph α)
    (hconn : G.Connected) (S : Finset α)
    (hS : S.card ≤ 2 * vertexConnectivity G)
    (hbad : S.card + 2 ≤ Fintype.card (SubComp G S)) :
    Conjecture199Statement G := by
  intro _ hhyp
  exfalso
  have htree := conjecture199_of_non_tough_sep_le_two_kappa G hconn S hS hbad
  omega

end TwoKappa

/-! ## Large non-tough separators and the independence number -/

/-- A large non-tough separator forces a large independence number:
if `2κ(G) + 1 ≤ |S|` and `c(G - S) ≥ |S| + 2`, then `2κ(G) + 3 ≤ α(G)`
(one representative in each component of `G - S` is independent). -/
theorem large_sep_non_tough_implies_indepNum (G : SimpleGraph α) (S : Finset α)
    (hS : 2 * vertexConnectivity G + 1 ≤ S.card)
    (hbad : S.card + 2 ≤ Fintype.card (SubComp G S)) :
    2 * vertexConnectivity G + 3 ≤ G.indepNum := by
  classical
  set κ := vertexConnectivity G with hκ
  letI := Fintype.ofFinite (SubComp G S)
  have hc : 2 * κ + 3 ≤ Nat.card (SubComp G S) := by
    have h := hbad
    rw [Fintype.card_eq_nat_card] at h
    omega
  obtain ⟨T, -, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (SubComp G S))) (by simpa using hc)
  let rep : SubComp G S → ↥((S : Set α)ᶜ) := fun C => Classical.choose C.nonempty_supp
  have hrep : ∀ C, rep C ∈ C := fun C => Classical.choose_spec C.nonempty_supp
  have hrep_inj : Function.Injective rep := by
    intro C C' h
    refine ConnectedComponent.eq_of_common_vertex (hrep C) ?_
    rw [h]
    exact hrep C'
  set L := T.image rep with hL
  have hLcard : L.card = 2 * κ + 3 := by
    rw [hL, Finset.card_image_of_injOn (fun a _ b _ h => hrep_inj h), hTcard]
  have hLind : G.IsIndepSet ((L.image Subtype.val : Finset α) : Set α) := by
    intro u hu v hv huv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨C, -, hCu⟩ := Finset.mem_image.mp hu'
    obtain ⟨C', -, hCv⟩ := Finset.mem_image.mp hv'
    have hCC' : C ≠ C' := fun h => huv (by rw [← hCu, ← hCv, h])
    exact not_adj_of_mem_ne hCC' (hCu ▸ hrep C) (hCv ▸ hrep C')
  have hLimg : (L.image Subtype.val).card = 2 * κ + 3 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hLcard]
  have := IsIndepSet.card_le_indepNum hLind
  omega

end ProofGen.Conjecture199
