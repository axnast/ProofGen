import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) `S4` Segment Length Bound (Module #29)

100% self-contained, unconditional Lean 4 formalization of **Bigalke–Jung (1979) `S4`**:
If `cyc : Fin L → V` is a longest cycle of `G`, and `P : Fin k → V` (`1 ≤ k`) is a simple
path disjoint from `range cyc` with `G.Adj (cyc 0) (P 0)` and `G.Adj (P (k-1)) (cyc (m+1))`
(`1 ≤ m`, `m + 1 < L`), then replacing the open segment `cyc 1, …, cyc m` by `P` yields
a valid simple cycle of length `L - m + k`, forcing **`k ≤ m`**!

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`seg_len_ge_path_len` (`S4`, `[propext, Quot.sound]`):**
   `k ≤ m` for any simple path `P : Fin k → V` joining `cyc 0` and `cyc (m + 1)`.
2. **`seg_len_ge_clique_card` (`S4` + `S3` corollary):**
   If `H : Finset V` is a nonempty clique disjoint from `range cyc` whose vertices are
   all adjacent to `cyc 0` and `cyc (m + 1)`, then **`H.card ≤ m`**!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJS4

open ProofGen.Conjecture199.BJLemma1

variable {V : Type*}

/-- **`S4` (Segment Length Lower Bound, Path Version):**
If `cyc` is a longest cycle of length `L`, `P : Fin k → V` (`1 ≤ k`) is an injective path
disjoint from `range cyc`, and `cyc 0 ~ P 0` and `P (k - 1) ~ cyc (m + 1)` (`1 ≤ m`, `m + 1 < L`),
then **`k ≤ m`**. -/
theorem seg_len_ge_path_len {G : SimpleGraph V} {L m k : ℕ}
    {cyc : Fin L → V} {P : Fin k → V}
    (hmax : IsLongestCycle G L cyc)
    (hm_ge : 1 ≤ m) (hm_lt : m + 1 < L) (hk_pos : 1 ≤ k)
    (hP_inj : Function.Injective P)
    (hP_adj : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩))
    (hP_disj : ∀ (i : Fin k) (j : Fin L), P i ≠ cyc j)
    (hv1 : G.Adj (cyc ⟨0, by omega⟩) (P ⟨0, hk_pos⟩))
    (hv2 : G.Adj (P ⟨k - 1, by omega⟩) (cyc ⟨m + 1, hm_lt⟩)) :
    k ≤ m := by
  by_contra hgt
  have hm_lt_k : m < k := by omega
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  let L' : ℕ := L - m + k
  have hL'_gt : L < L' := by omega
  have hL'_ge3 : 3 ≤ L' := by omega
  -- Explicit cycle of length `L - m + k`:
  --   `0 ↦ cyc 0`
  --   `1..k ↦ P 0, …, P (k-1)`
  --   `k+1..L'-1 ↦ cyc (m+1), …, cyc (L-1)`
  let cyc' : Fin L' → V := fun i =>
    if hi0 : i.val = 0 then cyc ⟨0, by omega⟩
    else if hi1 : i.val ≤ k then P ⟨i.val - 1, by omega⟩
    else cyc ⟨i.val - k + m, by have := i.isLt; omega⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [cyc', dite_eq_left ha0, dite_eq_right hb0] at hab
      split_ifs at hab
      · exact absurd hab.symm (hP_disj _ _)
      · have := congrArg Fin.val (hinj hab); simp at this; omega
    · simp only [cyc', dite_eq_right ha0, dite_eq_left hb0] at hab
      split_ifs at hab
      · exact absurd hab (hP_disj _ _)
      · have := congrArg Fin.val (hinj hab); simp at this; omega
    · by_cases ha1 : a.val ≤ k <;> by_cases hb1 : b.val ≤ k
      · simp only [cyc', dite_eq_right ha0, dite_eq_left ha1,
          dite_eq_right hb0, dite_eq_left hb1] at hab
        have := congrArg Fin.val (hP_inj hab); simp at this; exact Fin.ext (by omega)
      · simp only [cyc', dite_eq_right ha0, dite_eq_left ha1,
          dite_eq_right hb0, dite_eq_right hb1] at hab
        exact absurd hab (hP_disj _ _)
      · simp only [cyc', dite_eq_right ha0, dite_eq_right ha1,
          dite_eq_right hb0, dite_eq_left hb1] at hab
        exact absurd hab.symm (hP_disj _ _)
      · simp only [cyc', dite_eq_right ha0, dite_eq_right ha1,
          dite_eq_right hb0, dite_eq_right hb1] at hab
        have := congrArg Fin.val (hinj hab); simp at this; exact Fin.ext (by omega)
  have hcyc'_adj : ∀ i : Fin L', G.Adj (cyc' i) (cyc' (cSucc i)) := by
    intro i; have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hnext : cSucc i = ⟨1, by omega⟩ :=
        Fin.ext (by change (i.val + 1) % L' = 1; rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext]
      simp only [cyc', dite_eq_left hi0, dite_eq_right (by omega : ¬ (1 : ℕ) = 0),
        dite_eq_left (by omega : 1 ≤ k)]
      exact hv1
    · by_cases hi1_lt : i.val < k
      · have hnext : cSucc i = ⟨i.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hnext]
        simp only [cyc', dite_eq_right hi0, dite_eq_left (by omega : i.val ≤ k),
          dite_eq_right (by omega : ¬ i.val + 1 = 0), dite_eq_left (by omega : i.val + 1 ≤ k)]
        have hstep := hP_adj (i.val - 1) (by omega)
        simpa only [show i.val - 1 + 1 = i.val + 1 - 1 by omega] using hstep
      · by_cases hi1_eq : i.val = k
        · have hnext : cSucc i = ⟨i.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]
          simp only [cyc', dite_eq_right hi0, dite_eq_left (by omega : i.val ≤ k),
            dite_eq_right (by omega : ¬ i.val + 1 = 0), dite_eq_right (by omega : ¬ i.val + 1 ≤ k)]
          rw [show (⟨i.val - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ from Fin.ext (by simp only; omega),
              show (⟨i.val + 1 - k + m, by omega⟩ : Fin L) = ⟨m + 1, hm_lt⟩ from Fin.ext (by simp only; omega)]
          exact hv2
        · by_cases hilast : i.val + 1 = L'
          · have hnext : cSucc i = ⟨0, by omega⟩ :=
              Fin.ext (by change (i.val + 1) % L' = 0; rw [hilast, Nat.mod_self])
            rw [hnext]
            simp only [cyc', dite_eq_right hi0, dite_eq_right (by omega : ¬ i.val ≤ k),
              dite_eq_left (rfl : (0 : ℕ) = 0)]
            have hstep := hadj ⟨L - 1, by omega⟩
            have hc : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
              Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
            rw [hc] at hstep
            rwa [show (⟨i.val - k + m, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
          · have hnext : cSucc i = ⟨i.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]
            simp only [cyc', dite_eq_right hi0, dite_eq_right (by omega : ¬ i.val ≤ k),
              dite_eq_right (by omega : ¬ i.val + 1 = 0), dite_eq_right (by omega : ¬ i.val + 1 ≤ k)]
            have hstep := hadj ⟨i.val - k + m, by omega⟩
            have hc : cSucc (⟨i.val - k + m, by omega⟩ : Fin L) = ⟨i.val + 1 - k + m, by omega⟩ :=
              Fin.ext (by change (i.val - k + m + 1) % L = i.val + 1 - k + m; rw [Nat.mod_eq_of_lt (by omega)]; omega)
            rwa [hc] at hstep
  have hle := hmax.2 L' cyc' ⟨hL'_ge3, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **`S4` + `S3` Corollary (Clique Off-Cycle Component):**
If `H : Finset V` is a nonempty clique disjoint from `range cyc`, and every vertex of `H`
is adjacent to both `cyc 0` and `cyc (m + 1)`, then **`H.card ≤ m`**! -/
theorem seg_len_ge_clique_card {G : SimpleGraph V} {L m : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hm_ge : 1 ≤ m) (hm_lt : m + 1 < L)
    (hH_ne : H.Nonempty)
    (hH_clique : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y)
    (hH_disj : ∀ x ∈ H, ∀ j : Fin L, x ≠ cyc j)
    (hv1 : ∀ x ∈ H, G.Adj (cyc ⟨0, by omega⟩) x)
    (hv2 : ∀ x ∈ H, G.Adj x (cyc ⟨m + 1, hm_lt⟩)) :
    H.card ≤ m := by
  let e : Fin H.card ≃ H := H.equivFin.symm
  let P : Fin H.card → V := fun i => (e i).val
  have hk_pos : 1 ≤ H.card := Finset.card_pos.mpr hH_ne
  have hP_inj : Function.Injective P := by
    intro a b hab
    exact e.injective (Subtype.ext hab)
  have hP_adj : ∀ i : ℕ, (hi : i + 1 < H.card) → G.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩) := by
    intro i hi
    apply hH_clique _ (e ⟨i, by omega⟩).property _ (e ⟨i + 1, hi⟩).property
    intro heq
    have := congrArg Fin.val (hP_inj heq)
    simp at this
  exact seg_len_ge_path_len hmax hm_ge hm_lt hk_pos hP_inj hP_adj
    (fun i j => hH_disj _ (e i).property j)
    (hv1 _ (e ⟨0, hk_pos⟩).property)
    (hv2 _ (e ⟨H.card - 1, by omega⟩).property)

end ProofGen.Conjecture199.BJS4