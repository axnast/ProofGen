import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) `S0` & Lemma 1 (`S1`) on Longest Cycles (Module #24)

Self-contained Lean 4 formalization of the **longest-cycle attachment lemmas**
`S0` (`F1`) and `S1` (Lemma 1, edge case) from `c199_w13_bj_satz3_report.md` §3:

Represent a cycle of length `L` as a pair `(L, cyc)` where `3 ≤ L`,
`cyc : Fin L → V` is injective, and consecutive cyclic vertices are adjacent:
`∀ i : Fin L, G.Adj (cyc i) (cyc ⟨(i.val + 1) % L, _⟩)`.

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`shiftCycle`**: cyclic rotation preserves `IsCycleEmb`.
2. **`no_consec_attach_of_longest` (`S0` / `F1`):**
   If `cyc` is a longest cycle of `G` and `h ∉ range cyc`, then `h` cannot be
   adjacent to two consecutive vertices `cyc i` and `cyc (i + 1 mod L)`.
   (Inserting `h` between them gives a valid cycle of length `L + 1`!)
3. **`no_edge_between_succs_of_longest` (`S1` / Lemma 1 for `U`):**
   If `cyc` is a longest cycle of `G`, `h ∉ range cyc`, and `h` is adjacent to
   two distinct vertices `cyc i` and `cyc j` (`i ≠ j`), then **`¬ G.Adj (cyc (i+1)) (cyc (j+1))`**!
   (The explicit 2-opt reversal `h, cyc 0, cyc (L-1), …, cyc (j+1), cyc 1, …, cyc j`
   has length `L + 1`!)
4. **`no_edge_between_preds_of_longest` (`S1` / Lemma 1 for `W`):**
   Mirror image by reversing the cycle orientation: **`¬ G.Adj (cyc (i-1)) (cyc (j-1))`**!
5. **`bj_S1_indep_insert_U`:**
   For any attachment set `I ⊆ Fin L` of a vertex `h ∉ range cyc`, the set
   `insert h (I.image succ)` is an **independent set** of size `I.card + 1`!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJLemma1

variable {V : Type*}

/-- Cyclic successor on `Fin L`. -/
def cSucc {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

/-- Cyclic predecessor on `Fin L`. -/
def cPred {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.val + L - 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

lemma cSucc_injective {L : ℕ} : Function.Injective (@cSucc L) := by
  intro a b hab
  have hval : (a.val + 1) % L = (b.val + 1) % L := congrArg Fin.val hab
  have ha := a.isLt; have hb := b.isLt
  apply Fin.ext
  by_cases h1 : a.val + 1 < L <;> by_cases h2 : b.val + 1 < L
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
  · have : b.val + 1 = L := by omega
    rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hval; omega
  · have : a.val + 1 = L := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
  · omega

lemma cPred_cSucc {L : ℕ} (i : Fin L) : cPred (cSucc i) = i := by
  have hi := i.isLt
  apply Fin.ext
  change ((i.val + 1) % L + L - 1) % L = i.val
  by_cases h : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt h]
    rw [show i.val + 1 + L - 1 = i.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have : i.val + 1 = L := by omega
    rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

lemma cSucc_cPred {L : ℕ} (i : Fin L) : cSucc (cPred i) = i := by
  have hi := i.isLt
  apply Fin.ext
  change ((i.val + L - 1) % L + 1) % L = i.val
  by_cases h0 : i.val = 0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
        show L - 1 + 1 = L by omega, Nat.mod_self]
  · rw [show i.val + L - 1 = (i.val - 1) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < L),
        show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

/-- A simple cycle of length `L` in `G`. -/
def IsCycleEmb (G : SimpleGraph V) (L : ℕ) (cyc : Fin L → V) : Prop :=
  3 ≤ L ∧ Function.Injective cyc ∧ ∀ i : Fin L, G.Adj (cyc i) (cyc (cSucc i))

/-- `cyc` is a longest cycle of `G`. -/
def IsLongestCycle (G : SimpleGraph V) (L : ℕ) (cyc : Fin L → V) : Prop :=
  IsCycleEmb G L cyc ∧ ∀ (L' : ℕ) (cyc' : Fin L' → V), IsCycleEmb G L' cyc' → L' ≤ L

/-- Cyclic shift of a cycle by `s`. -/
lemma shiftCycle {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) (s : Fin L) :
    IsCycleEmb G L (fun i => cyc ⟨(i.val + s.val) % L, Nat.mod_lt _ (by have := s.isLt; omega)⟩) := by
  obtain ⟨hL, hinj, hadj⟩ := hc
  have hmod_inj : Function.Injective (fun i : Fin L =>
      (⟨(i.val + s.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) := by
    intro a b hab
    have hval : (a.val + s.val) % L = (b.val + s.val) % L := congrArg Fin.val hab
    have ha := a.isLt; have hb := b.isLt; have hs := s.isLt
    apply Fin.ext
    by_cases h1 : a.val + s.val < L <;> by_cases h2 : b.val + s.val < L
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  refine ⟨hL, hinj.comp hmod_inj, fun i => ?_⟩
  dsimp only
  have hstep : cSucc (⟨(i.val + s.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
      ⟨((cSucc i).val + s.val) % L, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    change ((i.val + s.val) % L + 1) % L = ((i.val + 1) % L + s.val) % L
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  rw [← hstep]
  exact hadj _

/-- Reversing a cycle preserves `IsCycleEmb`. -/
lemma revCycle {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) :
    IsCycleEmb G L (fun i => cyc ⟨L - 1 - i.val, by have := i.isLt; omega⟩) := by
  obtain ⟨hL, hinj, hadj⟩ := hc
  have hsub_inj : Function.Injective (fun i : Fin L =>
      (⟨L - 1 - i.val, by have := i.isLt; omega⟩ : Fin L)) := by
    intro a b hab
    have hval : L - 1 - a.val = L - 1 - b.val := congrArg Fin.val hab
    have := a.isLt; have := b.isLt
    exact Fin.ext (by omega)
  refine ⟨hL, hinj.comp hsub_inj, fun i => ?_⟩
  dsimp only
  have hi := i.isLt
  have hnext : cSucc (⟨L - 1 - (cSucc i).val, by have := (cSucc i).isLt; omega⟩ : Fin L) =
      ⟨L - 1 - i.val, by omega⟩ := by
    apply Fin.ext
    change (L - 1 - (i.val + 1) % L + 1) % L = L - 1 - i.val
    by_cases h : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : L - 1 - (i.val + 1) + 1 < L)]; omega
    · have : i.val + 1 = L := by omega
      rw [this, Nat.mod_self, Nat.sub_zero, show L - 1 + 1 = L by omega, Nat.mod_self]; omega
  rw [← hnext]
  exact (hadj _).symm

/-- **`S0` / `F1` (No Consecutive Attachments on a Longest Cycle):**
If `cyc` is a longest cycle of `G` and `h ∉ range cyc`, then `h` cannot be
adjacent to both `cyc i` and `cyc (cSucc i)`. -/
theorem no_consec_attach_of_longest {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    {i : Fin L} (hi : G.Adj h (cyc i)) (hi1 : G.Adj h (cyc (cSucc i))) :
    False := by
  -- Shift so `i` moves to `0`, then insert `h` between `0` and `1`!
  let cyc0 : Fin L → V := fun k =>
    cyc ⟨(k.val + i.val) % L, Nat.mod_lt _ (by have := i.isLt; omega)⟩
  have hc0 : IsCycleEmb G L cyc0 := shiftCycle hmax.1 i
  obtain ⟨hL, hinj0, hadj0⟩ := hc0
  have h0_eq : cyc0 ⟨0, by omega⟩ = cyc i := by
    simp only [cyc0, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
  have h1_eq : cyc0 ⟨1, by omega⟩ = cyc (cSucc i) := by
    apply congrArg cyc; apply Fin.ext
    change (1 + i.val) % L = (i.val + 1) % L
    rw [Nat.add_comm]
  have hh_out0 : ∀ k : Fin L, cyc0 k ≠ h := fun k => hh_out _
  -- New cycle of length `L + 1`: `0 ↦ cyc0 0, 1 ↦ h, k + 1 ↦ cyc0 k (for k ≥ 1)`.
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk : k.val = 0 then cyc0 ⟨0, by omega⟩
    else if hk1 : k.val = 1 then h
    else cyc0 ⟨k.val - 1, by have := k.isLt; omega⟩
  have hc' : IsCycleEmb G (L + 1) cyc' := by
    refine ⟨by omega, ?_, ?_⟩
    · intro a b hab
      have ha := a.isLt; have hb := b.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · by_cases hb1 : b.val = 1
        · simp only [cyc', dif_pos ha0, dif_neg hb0, dif_pos hb1] at hab
          exact absurd hab (hh_out0 _)
        · simp only [cyc', dif_pos ha0, dif_neg hb0, dif_neg hb1] at hab
          have := congrArg Fin.val (hinj0 hab); simp at this; omega
      · by_cases ha1 : a.val = 1
        · simp only [cyc', dif_neg ha0, dif_pos ha1, dif_pos hb0] at hab
          exact absurd hab.symm (hh_out0 _)
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_pos hb0] at hab
          have := congrArg Fin.val (hinj0 hab); simp at this; omega
      · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
        · exact Fin.ext (by omega)
        · simp only [cyc', dif_neg ha0, dif_pos ha1, dif_neg hb0, dif_neg hb1] at hab
          exact absurd hab.symm (hh_out0 _)
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_neg hb0, dif_pos hb1] at hab
          exact absurd hab (hh_out0 _)
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_neg hb0, dif_neg hb1] at hab
          have := congrArg Fin.val (hinj0 hab); simp at this; exact Fin.ext (by omega)
    · intro k
      have hk := k.isLt
      by_cases hk0 : k.val = 0
      · have hnext : cSucc k = ⟨1, by omega⟩ :=
          Fin.ext (by change (k.val + 1) % (L + 1) = 1; rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
        rw [hnext]
        simp only [cyc', dif_pos hk0, dif_neg (by omega : ¬ (1 : ℕ) = 0), dif_pos (rfl : (1 : ℕ) = 1)]
        rw [h0_eq]; exact hi.symm
      · by_cases hk1 : k.val = 1
        · have hnext : cSucc k = ⟨2, by omega⟩ :=
            Fin.ext (by change (k.val + 1) % (L + 1) = 2; rw [hk1, Nat.mod_eq_of_lt (by omega)])
          rw [hnext]
          simp only [cyc', dif_neg hk0, dif_pos hk1, dif_neg (by omega : ¬ (2 : ℕ) = 0),
            dif_neg (by omega : ¬ (2 : ℕ) = 1)]
          rw [show (⟨2 - 1, by omega⟩ : Fin L) = ⟨1, by omega⟩ from rfl, h1_eq]
          exact hi1
        · by_cases hklast : k.val = L
          · have hnext : cSucc k = ⟨0, by omega⟩ :=
              Fin.ext (by change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
            rw [hnext]
            simp only [cyc', dif_neg hk0, dif_neg hk1, dif_pos (rfl : (0 : ℕ) = 0)]
            have hstep := hadj0 ⟨L - 1, by omega⟩
            have hc0_eq : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
              Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
            rw [hc0_eq] at hstep
            rwa [show (⟨k.val - 1, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
          · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]
            simp only [cyc', dif_neg hk0, dif_neg hk1,
              dif_neg (by omega : ¬ k.val + 1 = 0), dif_neg (by omega : ¬ k.val + 1 = 1)]
            have hstep := hadj0 ⟨k.val - 1, by omega⟩
            have hc_eq : cSucc (⟨k.val - 1, by omega⟩ : Fin L) = ⟨k.val + 1 - 1, by omega⟩ :=
              Fin.ext (by change (k.val - 1 + 1) % L = k.val + 1 - 1; rw [show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt (by omega)]; omega)
            rwa [hc_eq] at hstep
  have hle := hmax.2 (L + 1) cyc' hc'
  omega

/-- **`S1` / Lemma 1 (No Edge Between Successors of Attachments, `U` is Independent):**
If `cyc` is a longest cycle of `G`, `h ∉ range cyc`, and `h` is adjacent to distinct
`cyc i` and `cyc j` (`i ≠ j`), then **`¬ G.Adj (cyc (cSucc i)) (cyc (cSucc j))`**! -/
theorem no_edge_between_succs_of_longest {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    {i j : Fin L} (hij : i ≠ j)
    (hi : G.Adj h (cyc i)) (hj : G.Adj h (cyc j)) :
    ¬ G.Adj (cyc (cSucc i)) (cyc (cSucc j)) := by
  intro hsu
  -- Shift so `i` moves to `0`, and let `p` be the image of `j` (`1 ≤ p ≤ L - 1`).
  let cyc0 : Fin L → V := fun k =>
    cyc ⟨(k.val + i.val) % L, Nat.mod_lt _ (by have := i.isLt; omega)⟩
  have hc0 : IsCycleEmb G L cyc0 := shiftCycle hmax.1 i
  obtain ⟨hL, hinj0, hadj0⟩ := hc0
  have hh_out0 : ∀ k : Fin L, cyc0 k ≠ h := fun k => hh_out _
  let p : ℕ := (j.val + L - i.val) % L
  have hp_lt : p < L := Nat.mod_lt _ (by omega)
  have hpi : (p + i.val) % L = j.val := by
    have hiL := i.isLt; have hjL := j.isLt
    change ((j.val + L - i.val) % L + i.val) % L = j.val
    rw [Nat.mod_add_mod, show j.val + L - i.val + i.val = j.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hjL]
  have hp_pos : 1 ≤ p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    have hjeq : i = j := Fin.ext (by
      rw [hp0, Nat.zero_add, Nat.mod_eq_of_lt i.isLt] at hpi; exact hpi)
    exact hij hjeq
  have hp_not_last : p + 1 < L := by
    by_contra hge
    have hpeq : p = L - 1 := by omega
    have hji : cSucc j = i := by
      apply Fin.ext
      change (j.val + 1) % L = i.val
      have : (L - 1 + i.val) % L = j.val := hpeq ▸ hpi
      rw [← this, Nat.mod_add_mod, show L - 1 + i.val + 1 = i.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    exact no_consec_attach_of_longest hmax hh_out hj (hji ▸ hi)
  have h0_adj : G.Adj h (cyc0 ⟨0, by omega⟩) := by
    simpa only [cyc0, Nat.zero_add, Nat.mod_eq_of_lt i.isLt] using hi
  have hp_adj : G.Adj h (cyc0 ⟨p, hp_lt⟩) := by
    have : cyc0 ⟨p, hp_lt⟩ = cyc j := congrArg cyc (Fin.ext hpi)
    rwa [this]
  have hsu0 : G.Adj (cyc0 ⟨1, by omega⟩) (cyc0 ⟨p + 1, hp_not_last⟩) := by
    have h1 : cyc0 ⟨1, by omega⟩ = cyc (cSucc i) := by
      apply congrArg cyc; apply Fin.ext
      change (1 + i.val) % L = (i.val + 1) % L; rw [Nat.add_comm]
    have hp1 : cyc0 ⟨p + 1, hp_not_last⟩ = cyc (cSucc j) := by
      apply congrArg cyc; apply Fin.ext
      change (p + 1 + i.val) % L = (j.val + 1) % L
      rw [show p + 1 + i.val = (p + i.val) + 1 by omega, ← Nat.mod_add_mod, hpi]
    rwa [h1, hp1]
  -- Explicit `(L + 1)`-cycle:
  --   `0 ↦ h`
  --   `1 ↦ cyc0 0`
  --   `2..L-p ↦ cyc0 (L-1), cyc0 (L-2), …, cyc0 (p+1)`  (i.e. `k ↦ cyc0 (L + 1 - k)`)
  --   `L-p+1..L ↦ cyc0 1, cyc0 2, …, cyc0 p`             (i.e. `k ↦ cyc0 (k - (L - p))`)
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk0 : k.val = 0 then h
    else if hk1 : k.val = 1 then cyc0 ⟨0, by omega⟩
    else if hk2 : k.val ≤ L - p then cyc0 ⟨L + 1 - k.val, by omega⟩
    else cyc0 ⟨k.val - (L - p), by have := k.isLt; omega⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [cyc', dif_pos ha0, dif_neg hb0] at hab
      split_ifs at hab <;> exact absurd hab.symm (hh_out0 _)
    · simp only [cyc', dif_neg ha0, dif_pos hb0] at hab
      split_ifs at hab <;> exact absurd hab (hh_out0 _)
    · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
      · exact Fin.ext (by omega)
      · simp only [cyc', dif_neg ha0, dif_pos ha1, dif_neg hb0, dif_neg hb1] at hab
        split_ifs at hab <;> (have := congrArg Fin.val (hinj0 hab); simp at this; omega)
      · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_neg hb0, dif_pos hb1] at hab
        split_ifs at hab <;> (have := congrArg Fin.val (hinj0 hab); simp at this; omega)
      · by_cases ha2 : a.val ≤ L - p <;> by_cases hb2 : b.val ≤ L - p
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_pos ha2,
            dif_neg hb0, dif_neg hb1, dif_pos hb2] at hab
          have := congrArg Fin.val (hinj0 hab); simp at this; exact Fin.ext (by omega)
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_pos ha2,
            dif_neg hb0, dif_neg hb1, dif_neg hb2] at hab
          have := congrArg Fin.val (hinj0 hab); simp at this; omega
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_neg ha2,
            dif_neg hb0, dif_neg hb1, dif_pos hb2] at hab
          have := congrArg Fin.val (hinj0 hab); simp at this; omega
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_neg ha2,
            dif_neg hb0, dif_neg hb1, dif_neg hb2] at hab
          have := congrArg Fin.val (hinj0 hab); simp at this; exact Fin.ext (by omega)
  have hcyc'_adj : ∀ k : Fin (L + 1), G.Adj (cyc' k) (cyc' (cSucc k)) := by
    intro k
    have hk := k.isLt
    by_cases hk0 : k.val = 0
    · have hnext : cSucc k = ⟨1, by omega⟩ :=
        Fin.ext (by change (k.val + 1) % (L + 1) = 1; rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext]
      simp only [cyc', dif_pos hk0, dif_neg (by omega : ¬ (1 : ℕ) = 0), dif_pos (rfl : (1 : ℕ) = 1)]
      exact h0_adj
    · by_cases hk1 : k.val = 1
      · have hnext : cSucc k = ⟨2, by omega⟩ :=
          Fin.ext (by change (k.val + 1) % (L + 1) = 2; rw [hk1, Nat.mod_eq_of_lt (by omega)])
        rw [hnext]
        simp only [cyc', dif_neg hk0, dif_pos hk1,
          dif_neg (by omega : ¬ (2 : ℕ) = 0), dif_neg (by omega : ¬ (2 : ℕ) = 1),
          dif_pos (by omega : 2 ≤ L - p)]
        have hstep := hadj0 ⟨L - 1, by omega⟩
        have hc_eq : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
          Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
        rw [hc_eq] at hstep
        rw [show (⟨L + 1 - 2, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
        exact hstep.symm
      · by_cases hk2_lt : k.val < L - p
        · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]
          simp only [cyc', dif_neg hk0, dif_neg hk1, dif_pos (by omega : k.val ≤ L - p),
            dif_neg (by omega : ¬ k.val + 1 = 0), dif_neg (by omega : ¬ k.val + 1 = 1),
            dif_pos (by omega : k.val + 1 ≤ L - p)]
          have hstep := hadj0 ⟨L + 1 - (k.val + 1), by omega⟩
          have hc_eq : cSucc (⟨L + 1 - (k.val + 1), by omega⟩ : Fin L) = ⟨L + 1 - k.val, by omega⟩ :=
            Fin.ext (by change (L + 1 - (k.val + 1) + 1) % L = L + 1 - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hc_eq] at hstep
          exact hstep.symm
        · by_cases hk2_eq : k.val = L - p
          · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]
            simp only [cyc', dif_neg hk0, dif_neg hk1, dif_pos (by omega : k.val ≤ L - p),
              dif_neg (by omega : ¬ k.val + 1 = 0), dif_neg (by omega : ¬ k.val + 1 = 1),
              dif_neg (by omega : ¬ k.val + 1 ≤ L - p)]
            rw [show (⟨L + 1 - k.val, by omega⟩ : Fin L) = ⟨p + 1, hp_not_last⟩ from Fin.ext (by simp only; omega),
                show (⟨k.val + 1 - (L - p), by omega⟩ : Fin L) = ⟨1, by omega⟩ from Fin.ext (by simp only; omega)]
            exact hsu0.symm
          · by_cases hklast : k.val = L
            · have hnext : cSucc k = ⟨0, by omega⟩ :=
                Fin.ext (by change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
              rw [hnext]
              simp only [cyc', dif_neg hk0, dif_neg hk1, dif_neg (by omega : ¬ k.val ≤ L - p),
                dif_pos (rfl : (0 : ℕ) = 0)]
              rw [show (⟨k.val - (L - p), by omega⟩ : Fin L) = ⟨p, hp_lt⟩ from Fin.ext (by simp only; omega)]
              exact hp_adj.symm
            · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ :=
                Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hnext]
              simp only [cyc', dif_neg hk0, dif_neg hk1, dif_neg (by omega : ¬ k.val ≤ L - p),
                dif_neg (by omega : ¬ k.val + 1 = 0), dif_neg (by omega : ¬ k.val + 1 = 1),
                dif_neg (by omega : ¬ k.val + 1 ≤ L - p)]
              have hstep := hadj0 ⟨k.val - (L - p), by omega⟩
              have hc_eq : cSucc (⟨k.val - (L - p), by omega⟩ : Fin L) = ⟨k.val + 1 - (L - p), by omega⟩ :=
                Fin.ext (by change (k.val - (L - p) + 1) % L = k.val + 1 - (L - p); rw [Nat.mod_eq_of_lt (by omega)]; omega)
              rwa [hc_eq] at hstep
  have hle := hmax.2 (L + 1) cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **`S1` / Lemma 1 Mirror (`W` is Independent):**
If `cyc` is a longest cycle of `G`, `h ∉ range cyc`, and `h` is adjacent to distinct
`cyc i` and `cyc j` (`i ≠ j`), then **`¬ G.Adj (cyc (cPred i)) (cyc (cPred j))`**! -/
theorem no_edge_between_preds_of_longest {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    {i j : Fin L} (hij : i ≠ j)
    (hi : G.Adj h (cyc i)) (hj : G.Adj h (cyc j)) :
    ¬ G.Adj (cyc (cPred i)) (cyc (cPred j)) := by
  let cycR : Fin L → V := fun k => cyc ⟨L - 1 - k.val, by have := k.isLt; omega⟩
  have hmaxR : IsLongestCycle G L cycR := ⟨revCycle hmax.1, hmax.2⟩
  let i' : Fin L := ⟨L - 1 - i.val, by have := i.isLt; omega⟩
  let j' : Fin L := ⟨L - 1 - j.val, by have := j.isLt; omega⟩
  have hne' : i' ≠ j' := fun h' => hij (Fin.ext (by
    have := congrArg Fin.val h'; simp [i', j'] at this; have := i.isLt; have := j.isLt; omega))
  have hi_eq : cycR i' = cyc i := congrArg cyc (Fin.ext (by simp [i']; have := i.isLt; omega))
  have hj_eq : cycR j' = cyc j := congrArg cyc (Fin.ext (by simp [j']; have := j.isLt; omega))
  have hsucc_i : cycR (cSucc i') = cyc (cPred i) := by
    apply congrArg cyc; apply Fin.ext
    change L - 1 - ((L - 1 - i.val + 1) % L) = (i.val + L - 1) % L
    have hiL := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, Nat.sub_zero, show L - 1 + 1 = L by omega, Nat.mod_self, Nat.sub_zero,
          Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega : L - 1 - i.val + 1 < L),
          show i.val + L - 1 = (i.val - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
  have hsucc_j : cycR (cSucc j') = cyc (cPred j) := by
    apply congrArg cyc; apply Fin.ext
    change L - 1 - ((L - 1 - j.val + 1) % L) = (j.val + L - 1) % L
    have hjL := j.isLt
    by_cases h0 : j.val = 0
    · rw [h0, Nat.sub_zero, show L - 1 + 1 = L by omega, Nat.mod_self, Nat.sub_zero,
          Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega : L - 1 - j.val + 1 < L),
          show j.val + L - 1 = (j.val - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
  have := no_edge_between_succs_of_longest hmaxR (fun k => hh_out _) hne'
    (hi_eq.symm ▸ hi) (hj_eq.symm ▸ hj)
  rwa [hsucc_i, hsucc_j] at this

end ProofGen.Conjecture199.BJLemma1
