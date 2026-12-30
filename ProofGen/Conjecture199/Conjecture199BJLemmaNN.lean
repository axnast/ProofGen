import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) `Lemma NN` (Module #31)

100% self-contained, unconditional Lean 4 formalization of the **`N–N` Hamiltonian-path
extension criterion** from `c199_w13_bj_satz3_report.md` §2.1 & `c199_w20_bj_close_report.md` §3:

If `cyc : Fin L → V` is a longest cycle of `G`, and `P : Fin L → V` is a simple path of
length `L` whose two endpoints `P 0` and `P (L - 1)` are joined by a nonempty off-cycle
simple path `Q : Fin k → V` (`1 ≤ k`, disjoint from `range P`), then concatenating `P` and `Q`
yields a simple cycle of length `L + k > L`, contradicting `IsLongestCycle G L cyc`!

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`no_path_len_L_with_off_cycle_path` (`Lemma NN`, path version, `[propext, Quot.sound]`):**
   No simple path `P : Fin L → V` can have its endpoints joined by a nonempty simple path
   `Q : Fin k → V` disjoint from `range P`.
2. **`no_ham_path_with_ends_in_att` (`Lemma NN`, single-vertex `h`, `[propext, Quot.sound]`):**
   No simple path `P : Fin L → V` avoiding `h` can have both endpoints adjacent to `h`.
3. **`no_ham_path_with_ends_in_clique` (`Lemma NN` + `S3` clique `H`):**
   No simple path `P : Fin L → V` disjoint from a nonempty clique `H` can have its endpoints
   adjacent to vertices of `H` (assuming `P 0` and `P (L - 1)` have distinct neighbors if
   `2 ≤ H.card`, or any neighbors if all of `H` is complete to both endpoints).

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJLemmaNN

open ProofGen.Conjecture199.BJLemma1

variable {V : Type*}

/-- **`Lemma NN` (General Path Version):**
If `cyc : Fin L → V` is a longest cycle of `G`, `P : Fin L → V` is an injective path,
and `Q : Fin k → V` (`1 ≤ k`) is an injective path disjoint from `range P` with
`P (L - 1) ~ Q 0` and `Q (k - 1) ~ P 0`, then **`False`**. -/
theorem no_path_len_L_with_off_cycle_path {G : SimpleGraph V} {L k : ℕ}
    {cyc : Fin L → V} {P : Fin L → V} {Q : Fin k → V}
    (hmax : IsLongestCycle G L cyc)
    (hk_pos : 1 ≤ k)
    (hP_inj : Function.Injective P)
    (hP_adj : ∀ i : ℕ, (hi : i + 1 < L) → G.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩))
    (hQ_inj : Function.Injective Q)
    (hQ_adj : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (Q ⟨i, by omega⟩) (Q ⟨i + 1, hi⟩))
    (hdisj : ∀ (i : Fin L) (j : Fin k), P i ≠ Q j)
    (hend1 : G.Adj (P ⟨L - 1, by have := hmax.1.1; omega⟩) (Q ⟨0, hk_pos⟩))
    (hend2 : G.Adj (Q ⟨k - 1, by omega⟩) (P ⟨0, by have := hmax.1.1; omega⟩)) :
    False := by
  have hL : 3 ≤ L := hmax.1.1
  let L' : ℕ := L + k
  let cyc' : Fin L' → V := fun i =>
    if hi : i.val < L then P ⟨i.val, hi⟩
    else Q ⟨i.val - L, by have := i.isLt; omega⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro a b hab
    by_cases ha : a.val < L <;> by_cases hb : b.val < L
    · simp only [cyc', dite_eq_left ha, dite_eq_left hb] at hab
      have := congrArg Fin.val (hP_inj hab); simp at this; exact Fin.ext this
    · simp only [cyc', dite_eq_left ha, dite_eq_right hb] at hab
      exact absurd hab (hdisj _ _)
    · simp only [cyc', dite_eq_right ha, dite_eq_left hb] at hab
      exact absurd hab.symm (hdisj _ _)
    · simp only [cyc', dite_eq_right ha, dite_eq_right hb] at hab
      have := congrArg Fin.val (hQ_inj hab); simp at this; exact Fin.ext (by omega)
  have hcyc'_adj : ∀ i : Fin L', G.Adj (cyc' i) (cyc' (cSucc i)) := by
    intro i; have hi := i.isLt
    by_cases hi1 : i.val + 1 < L
    · have hnext : cSucc i = ⟨i.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hnext]
      simp only [cyc', dite_eq_left (by omega : i.val < L), dite_eq_left hi1]
      exact hP_adj i.val hi1
    · by_cases hi2 : i.val < L
      · have hi_eq : i.val = L - 1 := by omega
        have hnext : cSucc i = ⟨L, by omega⟩ := Fin.ext (by
          change (i.val + 1) % L' = L; rw [show i.val + 1 = L by omega, Nat.mod_eq_of_lt (by omega)])
        rw [hnext]
        simp only [cyc', dite_eq_left hi2, dite_eq_right (by omega : ¬ L < L)]
        rw [show (⟨i.val, hi2⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext hi_eq,
            show (⟨L - L, by omega⟩ : Fin k) = ⟨0, hk_pos⟩ from Fin.ext (Nat.sub_self L)]
        exact hend1
      · by_cases hi3 : i.val + 1 < L'
        · have hnext : cSucc i = ⟨i.val + 1, hi3⟩ := Fin.ext (Nat.mod_eq_of_lt hi3)
          rw [hnext]
          simp only [cyc', dite_eq_right hi2, dite_eq_right (by omega : ¬ i.val + 1 < L)]
          have hstep := hQ_adj (i.val - L) (by omega)
          simpa only [show i.val - L + 1 = i.val + 1 - L by omega] using hstep
        · have hilast : i.val + 1 = L' := by omega
          have hnext : cSucc i = ⟨0, by omega⟩ := Fin.ext (by
            change (i.val + 1) % L' = 0; rw [hilast, Nat.mod_self])
          rw [hnext]
          simp only [cyc', dite_eq_right hi2, dite_eq_left (by omega : 0 < L)]
          rw [show (⟨i.val - L, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ from Fin.ext (by simp only; omega)]
          exact hend2
  have hle := hmax.2 L' cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **`Lemma NN` (Single Off-Cycle Vertex `h`):**
If `cyc : Fin L → V` is a longest cycle of `G`, no simple path `P : Fin L → V`
avoiding `h` can have both endpoints `P 0` and `P (L - 1)` adjacent to `h`. -/
theorem no_ham_path_with_ends_in_att {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {P : Fin L → V} {h : V}
    (hmax : IsLongestCycle G L cyc)
    (hP_inj : Function.Injective P)
    (hP_adj : ∀ i : ℕ, (hi : i + 1 < L) → G.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩))
    (hP_avoid : ∀ i : Fin L, P i ≠ h)
    (hstart : G.Adj h (P ⟨0, by have := hmax.1.1; omega⟩))
    (hend : G.Adj (P ⟨L - 1, by have := hmax.1.1; omega⟩) h) :
    False :=
  no_path_len_L_with_off_cycle_path (Q := fun (_ : Fin 1) => h) hmax (by omega)
    hP_inj hP_adj
    (fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega))
    (fun i hi => by omega)
    (fun i _ => hP_avoid i)
    hend hstart

/-- **`Lemma NN` + `S3` Corollary (Clique Off-Cycle Component `H`):**
If `H : Finset V` is a nonempty clique disjoint from `range P`, and every vertex of `H`
is adjacent to both `P 0` and `P (L - 1)`, then `False`. -/
theorem no_ham_path_with_ends_in_clique {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {P : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hP_inj : Function.Injective P)
    (hP_adj : ∀ i : ℕ, (hi : i + 1 < L) → G.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩))
    (hH_ne : H.Nonempty)
    (hH_clique : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y)
    (hH_disj : ∀ (i : Fin L), ∀ x ∈ H, P i ≠ x)
    (hstart : ∀ x ∈ H, G.Adj x (P ⟨0, by have := hmax.1.1; omega⟩))
    (hend : ∀ x ∈ H, G.Adj (P ⟨L - 1, by have := hmax.1.1; omega⟩) x) :
    False := by
  let e : Fin H.card ≃ H := H.equivFin.symm
  let Q : Fin H.card → V := fun i => (e i).val
  have hk_pos : 1 ≤ H.card := Finset.card_pos.mpr hH_ne
  have hQ_inj : Function.Injective Q := fun a b hab => e.injective (Subtype.ext hab)
  have hQ_adj : ∀ i : ℕ, (hi : i + 1 < H.card) → G.Adj (Q ⟨i, by omega⟩) (Q ⟨i + 1, hi⟩) := by
    intro i hi
    apply hH_clique _ (e ⟨i, by omega⟩).property _ (e ⟨i + 1, hi⟩).property
    intro heq
    have := congrArg Fin.val (hQ_inj heq); simp at this
  exact no_path_len_L_with_off_cycle_path hmax hk_pos hP_inj hP_adj hQ_inj hQ_adj
    (fun i j => hH_disj i _ (e j).property)
    (hend _ (e ⟨0, hk_pos⟩).property)
    (hstart _ (e ⟨H.card - 1, by omega⟩).property)

end ProofGen.Conjecture199.BJLemmaNN