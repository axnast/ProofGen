import ProofGen.Conjecture199.Conjecture199GapEx1Master
import ProofGen.Conjecture199.Conjecture199ChvatalErdos

/-!
# WOWII Conjecture 199 — General `κ`-Connected `TreeLe G (κ + 2)` Bounds (Module #298)

**One unified theorem covering ALL `κ ≥ 1` simultaneously** (specializing to
A.1 at `κ = 2`, A.2 at `κ = 3`, A.4 at `κ ≥ 6`):

1. **`deg_ge_kappa_of_vertexConnectivity_ge`**:
   In any connected graph with `κ ≤ vertexConnectivity G` and `κ + 1 ≤ |V|`,
   every vertex `v` has degree at least `κ`.
2. **`kappa_mul_indep_le_kappa_add_one_mul_compl`**:
   Under `TreeLe G (κ + 2)`, for ANY independent set `I`:
     **`κ * I.card ≤ (κ + 1) * (Finset.univ \ I).card`**
   (equivalently **`(2 * κ + 1) * I.card ≤ (κ + 1) * |V|`**)!
3. **`non_traceable_kappa_tree_bounds`**:
   Every non-traceable `κ`-connected graph (`κ + 1 ≤ |V|`) with `TreeLe G (κ + 2)`
   satisfies:
   - **`κ + 2 ≤ G.indepNum`**,
   - **`κ + 1 ≤ Fintype.card V - G.indepNum`**,
   - **`2 * κ + 3 ≤ Fintype.card V`**,
   - **`(2 * κ + 1) * G.indepNum ≤ (κ + 1) * Fintype.card V`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.KappaGe4TreeBound

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.GapEx1Master

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex in a `κ`-connected graph on `≥ κ + 1` vertices has degree `≥ κ`. -/
theorem deg_ge_kappa_of_vertexConnectivity_ge {G : SimpleGraph V} {κ : ℕ}
    (hG : G.Connected) (hκ : κ ≤ vertexConnectivity G)
    (hn : κ + 1 ≤ Fintype.card V) (v : V) :
    κ ≤ (open scoped Classical in Finset.univ.filter (G.Adj v)).card := by
  classical
  by_contra hlt
  have hle : (Finset.univ.filter (G.Adj v)).card ≤ κ - 1 := by omega
  let S := Finset.univ.filter (G.Adj v)
  have hSle : S.card ≤ κ - 1 := hle
  have hv_not : v ∉ S := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hnc : ¬ (G.induce (S : Set V)ᶜ).Connected := by
    intro hconn
    have hcard : (insert v S).card ≤ κ := by
      rw [Finset.card_insert_of_notMem hv_not]; omega
    have hlt' : (insert v S).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
    have hwv : w ≠ v := fun h => hw (by simp [h])
    have hwS : w ∉ S := fun h => hw (by simp [h])
    obtain ⟨p⟩ := hconn.preconnected ⟨v, hv_not⟩ ⟨w, hwS⟩
    cases p with
    | nil => exact hwv rfl
    | @cons _ u _ hvu _ => exact u.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩)
  have hκ_le : vertexConnectivity G ≤ S.card := by
    unfold vertexConnectivity
    rw [ite_eq_left hG]
    exact Nat.sInf_le ⟨S, rfl, Or.inl hnc⟩
  omega

/-- **General double-counting bound for ALL `κ` (Module #298):**
For any `κ`-connected graph (`κ + 1 ≤ |V|`) with `TreeLe G (κ + 2)` and any
independent set `I`, **`κ * I.card ≤ (κ + 1) * (Finset.univ \ I).card`**. -/
theorem kappa_mul_indep_le_kappa_add_one_mul_compl {G : SimpleGraph V} {κ : ℕ}
    (hG : G.Connected) (hκ : κ ≤ vertexConnectivity G)
    (hn : κ + 1 ≤ Fintype.card V) (htree : TreeLe G (κ + 2))
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    κ * I.card ≤ (κ + 1) * (Finset.univ \ I).card := by
  classical
  let R := Finset.univ \ I
  have hlow : ∀ v ∈ I, κ ≤ (R.filter (G.Adj v)).card := fun v hv => by
    have hsub : Finset.univ.filter (G.Adj v) ⊆ R.filter (G.Adj v) := fun u hu => by
      have hvu := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huI => ?_⟩, hvu⟩
      exact hI hv huI (G.ne_of_adj hvu) hvu
    exact (deg_ge_kappa_of_vertexConnectivity_ge hG hκ hn v).trans (Finset.card_le_card hsub)
  have hhigh : ∀ r ∈ R, (I.filter (G.Adj r)).card ≤ κ + 1 := fun r hr => by
    have hr_not : r ∉ I.filter (G.Adj r) := fun h =>
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mp h).1
    have hind' : G.IsIndepSet ((I.filter (G.Adj r)) : Set V) :=
      hI.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
    exact star_bound_of_tree_le_kappa_add_two htree hr_not hind'
      (fun x hx => (Finset.mem_filter.mp hx).2)
  have hsum_eq : ∑ v ∈ I, (R.filter (G.Adj v)).card = ∑ r ∈ R, (I.filter (G.Adj r)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj v r
    · simp [h, h.symm]
    · simp [h, show ¬ G.Adj r v from fun h' => h h'.symm]
  have hL : κ * I.card ≤ ∑ v ∈ I, (R.filter (G.Adj v)).card := by
    calc κ * I.card = ∑ _v ∈ I, κ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ I, (R.filter (G.Adj v)).card := Finset.sum_le_sum hlow
  have hU : ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ (κ + 1) * R.card := by
    calc ∑ r ∈ R, (I.filter (G.Adj r)).card ≤ ∑ _r ∈ R, (κ + 1) := Finset.sum_le_sum hhigh
      _ = (κ + 1) * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  change κ * I.card ≤ (κ + 1) * R.card
  omega

/-- **General minimal-counterexample bounds for ALL `κ` (Module #298):**
Every non-traceable `κ`-connected graph (`κ + 1 ≤ |V|`) with `TreeLe G (κ + 2)`
satisfies: `κ + 2 ≤ α(G)`, `κ + 1 ≤ |V| - α(G)`, `2κ + 3 ≤ |V|`, and
`(2κ + 1) * α(G) ≤ (κ + 1) * |V|`. -/
theorem non_traceable_kappa_tree_bounds {G : SimpleGraph V} {κ : ℕ}
    (hκ1 : 1 ≤ κ)
    (hG : G.Connected) (hκ : κ ≤ vertexConnectivity G)
    (hn : κ + 1 ≤ Fintype.card V) (htree : TreeLe G (κ + 2))
    (hnot : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    κ + 2 ≤ G.indepNum ∧
    κ + 1 ≤ Fintype.card V - G.indepNum ∧
    2 * κ + 3 ≤ Fintype.card V ∧
    (2 * κ + 1) * G.indepNum ≤ (κ + 1) * Fintype.card V := by
  have hα : κ + 2 ≤ G.indepNum := by
    by_contra hlt
    exact hnot (hamPath_of_alpha_le_kappa_add_one G hG (by omega))
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hR : (Finset.univ \ I).card = Fintype.card V - G.indepNum := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hI.card_eq]
  have hmul := kappa_mul_indep_le_kappa_add_one_mul_compl hG hκ hn htree hI.isIndepSet
  rw [hI.card_eq, hR] at hmul
  have hR_ge : κ + 1 ≤ Fintype.card V - G.indepNum := by
    by_contra hlt
    have hle : Fintype.card V - G.indepNum ≤ κ := by omega
    have h1 : κ * (κ + 2) ≤ κ * G.indepNum := Nat.mul_le_mul_left κ hα
    have h2 : (κ + 1) * (Fintype.card V - G.indepNum) ≤ (κ + 1) * κ := Nat.mul_le_mul_left (κ + 1) hle
    have h3 : κ * (κ + 2) ≤ (κ + 1) * κ := h1.trans (hmul.trans h2)
    nlinarith
  have hsum : (2 * κ + 1) * G.indepNum ≤ (κ + 1) * Fintype.card V := by
    have hle_n : G.indepNum ≤ Fintype.card V := by
      have := Finset.card_le_univ I; rwa [hI.card_eq] at this
    have hle_m : (κ + 1) * G.indepNum ≤ (κ + 1) * Fintype.card V :=
      Nat.mul_le_mul_left (κ + 1) hle_n
    rw [Nat.mul_sub] at hmul
    rw [show (2 * κ + 1) * G.indepNum = κ * G.indepNum + (κ + 1) * G.indepNum by ring]
    omega
  refine ⟨hα, hR_ge, by omega, hsum⟩

end ProofGen.Conjecture199.KappaGe4TreeBound
