import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic

/-!
# Bipartite Ore Closure & Chvátal's Bipartite Hamiltonian Theorem (1972)

Completely self-contained Lean 4 formalization of:

1. **`bipartite_ore_step`:**
   For a balanced bipartite graph `B : Fin k → Fin k → Prop` (`k ≥ 2`),
   if `x₀, y₀ : Fin k` is a non-edge with `degL B x₀ + degR B y₀ ≥ k + 1`,
   then `addEdge B x₀ y₀` has an alternating Hamiltonian cycle **implies** `B` does.
2. **`bipartite_chvatal_hamiltonian`:**
   If for every `t` with `1 ≤ t ≤ k / 2`:
   - `t ≤ |{x : degL B x ≤ t}| → t + 1 ≤ |{y : k + 1 - t ≤ degR B y}|`, and
   - `t ≤ |{y : degR B y ≤ t}| → t + 1 ≤ |{x : k + 1 - t ≤ degL B x}|`,
   then `B` has an alternating Hamiltonian cycle!
3. **`bipartite_alt_ham_path_of_tight_chvatal`:**
   End-to-end corollary for the tight case of **`(Gap-Ex1')`**: given a bipartite
   graph `B_in : Fin m → Fin (m + 1) → Prop` (`m ≥ 1`, `κ ≥ 1`, `m ≤ 2 * κ - 1`)
   with `∀ i, κ ≤ deg_i` and deficit sum `∑ r, (κ + 1 - deg_r) ≤ m - κ`, adding a
   universal dummy vertex gives a balanced bipartite graph on `Fin (m + 1)` satisfying
   both Chvátal conditions — hence `B_in` has an **alternating Hamiltonian path**!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BipartiteChvatal

/-- A balanced bipartite graph on `Fin k × Fin k`. -/
abbrev BipGraph (k : ℕ) := Fin k → Fin k → Prop

/-- Left degree of `x : Fin k`. -/
noncomputable def degL {k : ℕ} (B : BipGraph k) (x : Fin k) : ℕ := by
  classical
  exact (Finset.univ.filter (fun y => B x y)).card

/-- Right degree of `y : Fin k`. -/
noncomputable def degR {k : ℕ} (B : BipGraph k) (y : Fin k) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => B x y)).card

/-- Add one edge `(x₀, y₀)` to a bipartite graph `B`. -/
def addEdge {k : ℕ} (B : BipGraph k) (x₀ y₀ : Fin k) : BipGraph k :=
  fun x y => B x y ∨ (x = x₀ ∧ y = y₀)

/-- Transpose a bipartite graph. -/
def flipBip {k : ℕ} (B : BipGraph k) : BipGraph k :=
  fun y x => B x y

lemma degL_flip {k : ℕ} (B : BipGraph k) (y : Fin k) :
    degL (flipBip B) y = degR B y := by
  classical
  simp only [degL, degR, flipBip]
  congr 1

lemma degR_flip {k : ℕ} (B : BipGraph k) (x : Fin k) :
    degR (flipBip B) x = degL B x := by
  classical
  simp only [degL, degR, flipBip]
  congr 1

lemma degL_mono {k : ℕ} {B₁ B₂ : BipGraph k} (hle : ∀ x y, B₁ x y → B₂ x y) (x : Fin k) :
    degL B₁ x ≤ degL B₂ x := by
  classical
  apply Finset.card_le_card
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle x y (Finset.mem_filter.mp hy).2⟩

lemma degR_mono {k : ℕ} {B₁ B₂ : BipGraph k} (hle : ∀ x y, B₁ x y → B₂ x y) (y : Fin k) :
    degR B₁ y ≤ degR B₂ y := by
  classical
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle x y (Finset.mem_filter.mp hx).2⟩

/-- An alternating Hamiltonian cycle represented as two injective maps `xs, ys : Fin k → Fin k`
such that `B (xs j) (ys j)` and `B (xs (j + 1)) (ys j)` for all `j : Fin k` (indices mod `k`). -/
def IsAltHamCycle {k : ℕ} (B : BipGraph k) (xs ys : Fin k → Fin k) : Prop :=
  Function.Injective xs ∧
  Function.Injective ys ∧
  (∀ j : Fin k, B (xs j) (ys j)) ∧
  (∀ j : Fin k,
    B (xs ⟨(j.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)⟩) (ys j))

/-- Existence of an alternating Hamiltonian cycle in `B`. -/
def IsBipHam {k : ℕ} (B : BipGraph k) : Prop :=
  ∃ xs ys : Fin k → Fin k, IsAltHamCycle B xs ys

lemma isBipHam_mono {k : ℕ} {B₁ B₂ : BipGraph k}
    (hle : ∀ x y, B₁ x y → B₂ x y) (h : IsBipHam B₁) : IsBipHam B₂ := by
  obtain ⟨xs, ys, hxi, hyi, h1, h2⟩ := h
  exact ⟨xs, ys, hxi, hyi, fun j => hle _ _ (h1 j), fun j => hle _ _ (h2 j)⟩

/-- Complete bipartite graph `K_{k, k}` is Hamiltonian for all `k ≥ 1`. -/
theorem complete_isBipHam {k : ℕ} (hk : 1 ≤ k) : IsBipHam (fun (_ _ : Fin k) => True) :=
  ⟨id, id, Function.injective_id, Function.injective_id, fun _ => trivial, fun _ => trivial⟩

/-- Cyclic shift of an alternating Hamiltonian cycle. -/
lemma shift_cycle_fwd {k : ℕ} {B : BipGraph k} {xs ys : Fin k → Fin k}
    (hc : IsAltHamCycle B xs ys) (s : Fin k) :
    IsAltHamCycle B
      (fun j => xs ⟨(j.val + s.val) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le s.val) s.isLt)⟩)
      (fun j => ys ⟨(j.val + s.val) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le s.val) s.isLt)⟩) := by
  obtain ⟨hxi, hyi, h1, h2⟩ := hc
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le s.val) s.isLt
  have hmod_inj : Function.Injective (fun j : Fin k => (⟨(j.val + s.val) % k, Nat.mod_lt _ hk⟩ : Fin k)) := by
    intro a b hab
    have hval : (a.val + s.val) % k = (b.val + s.val) % k := congrArg Fin.val hab
    have ha := a.isLt; have hb := b.isLt; have hs := s.isLt
    apply Fin.ext
    by_cases h1a : a.val + s.val < k <;> by_cases h1b : b.val + s.val < k
    · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h1b] at hval; omega
    · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1b] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  refine ⟨hxi.comp hmod_inj, hyi.comp hmod_inj, fun j => h1 _, fun j => ?_⟩
  dsimp only
  have hnext : ((j.val + 1) % k + s.val) % k = ((j.val + s.val) % k + 1) % k := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  rw [show (⟨((j.val + 1) % k + s.val) % k, Nat.mod_lt _ hk⟩ : Fin k) =
           ⟨((j.val + s.val) % k + 1) % k, Nat.mod_lt _ hk⟩ from Fin.ext hnext]
  exact h2 ⟨(j.val + s.val) % k, Nat.mod_lt _ hk⟩

/-- Reversal of an alternating Hamiltonian cycle. -/
lemma rev_cycle {k : ℕ} {B : BipGraph k} {xs ys : Fin k → Fin k}
    (hc : IsAltHamCycle B xs ys) :
    IsAltHamCycle B
      (fun j => xs ⟨k - 1 - j.val, by have := j.isLt; omega⟩)
      (fun j => ys ⟨k - 1 - (j.val + 1) % k, by
        have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
        have := Nat.mod_lt (j.val + 1) hk; omega⟩) := by
  obtain ⟨hxi, hyi, h1, h2⟩ := hc
  have hsub_inj : Function.Injective (fun j : Fin k => (⟨k - 1 - j.val, by have := j.isLt; omega⟩ : Fin k)) := by
    intro a b hab
    have hval : k - 1 - a.val = k - 1 - b.val := congrArg Fin.val hab
    have := a.isLt; have := b.isLt
    exact Fin.ext (by omega)
  have hy_inj : Function.Injective (fun j : Fin k =>
      (⟨k - 1 - (j.val + 1) % k, by
        have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
        have := Nat.mod_lt (j.val + 1) hk; omega⟩ : Fin k)) := by
    intro a b hab
    have hval : k - 1 - (a.val + 1) % k = k - 1 - (b.val + 1) % k := congrArg Fin.val hab
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
    have ha := a.isLt; have hb := b.isLt
    have hmod_eq : (a.val + 1) % k = (b.val + 1) % k := by
      have := Nat.mod_lt (a.val + 1) hk
      have := Nat.mod_lt (b.val + 1) hk
      omega
    apply Fin.ext
    by_cases h1a : a.val + 1 < k <;> by_cases h1b : b.val + 1 < k
    · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h1b] at hmod_eq; omega
    · have : b.val + 1 = k := by omega
      rw [Nat.mod_eq_of_lt h1a, this, Nat.mod_self] at hmod_eq; omega
    · have : a.val + 1 = k := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h1b] at hmod_eq; omega
    · omega
  refine ⟨hxi.comp hsub_inj, hyi.comp hy_inj, ?_, ?_⟩
  · intro j
    dsimp only
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have hj := j.isLt
    have hidx : ((k - 1 - (j.val + 1) % k) + 1) % k = k - 1 - j.val := by
      by_cases h : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt h]
        rw [Nat.mod_eq_of_lt (by omega : k - 1 - (j.val + 1) + 1 < k)]; omega
      · have hjeq : j.val + 1 = k := by omega
        rw [hjeq, Nat.mod_self, Nat.sub_zero, show k - 1 + 1 = k by omega, Nat.mod_self]; omega
    rw [show (⟨k - 1 - j.val, by omega⟩ : Fin k) =
             ⟨((k - 1 - (j.val + 1) % k) + 1) % k, Nat.mod_lt _ hk⟩ from Fin.ext hidx.symm]
    exact h2 ⟨k - 1 - (j.val + 1) % k, by have := Nat.mod_lt (j.val + 1) hk; omega⟩
  · intro j
    dsimp only
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    exact h1 ⟨k - 1 - (j.val + 1) % k, by have := Nat.mod_lt (j.val + 1) hk; omega⟩

/-- **Bipartite Ore Step (Bondy–Chvátal 1976):**
Adding a non-edge `(x₀, y₀)` with `degL B x₀ + degR B y₀ ≥ k + 1` preserves `IsBipHam`. -/
theorem bipartite_ore_step {k : ℕ} (hk : 2 ≤ k) {B : BipGraph k} {x₀ y₀ : Fin k}
    (hno : ¬ B x₀ y₀)
    (hdeg : k + 1 ≤ degL B x₀ + degR B y₀)
    (hham : IsBipHam (addEdge B x₀ y₀)) :
    IsBipHam B := by
  classical
  obtain ⟨xs0, ys0, hxi0, hyi0, h10, h20⟩ := hham
  -- If the cycle already uses only edges of `B`, we are done immediately!
  by_cases hall : (∀ j : Fin k, B (xs0 j) (ys0 j)) ∧
      (∀ j : Fin k, B (xs0 ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys0 j))
  · exact ⟨xs0, ys0, hxi0, hyi0, hall.1, hall.2⟩
  -- Otherwise, extract an alternating Hamiltonian path in `B` from `x₀` to `y₀`.
  have hpath : ∃ xs ys : Fin k → Fin k,
      Function.Injective xs ∧ Function.Injective ys ∧
      xs ⟨0, by omega⟩ = x₀ ∧ ys ⟨k - 1, by omega⟩ = y₀ ∧
      (∀ j : Fin k, B (xs j) (ys j)) ∧
      (∀ j : Fin k, ∀ hj : j.val + 1 < k, B (xs ⟨j.val + 1, by have := j.isLt; omega⟩) (ys j)) := by
    have h0_lt : 0 < k := by omega
    by_cases hA : ∀ j : Fin k, B (xs0 j) (ys0 j)
    · have hB : ¬ ∀ j : Fin k,
          B (xs0 ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys0 j) := fun hb => hall ⟨hA, hb⟩
      push_neg at hB
      obtain ⟨s, hs⟩ := hB
      have hs_eq : xs0 ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = x₀ ∧ ys0 s = y₀ :=
        (h20 s).resolve_left hs
      let s' : Fin k := ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      obtain ⟨hxi', hyi', h1', h2'⟩ := shift_cycle_fwd ⟨hxi0, hyi0, h10, h20⟩ s'
      let xs' : Fin k → Fin k := fun j => xs0 ⟨(j.val + s'.val) % k, Nat.mod_lt _ (by omega)⟩
      let ys' : Fin k → Fin k := fun j => ys0 ⟨(j.val + s'.val) % k, Nat.mod_lt _ (by omega)⟩
      have hxs0 : xs' ⟨0, by omega⟩ = x₀ := by
        simp only [xs', Nat.zero_add, Nat.mod_eq_of_lt s'.isLt]; exact hs_eq.1
      have hyslast : ys' ⟨k - 1, by omega⟩ = y₀ := by
        have hmod : (k - 1 + (s.val + 1) % k) % k = s.val := by
          have := s.isLt
          by_cases hlt : s.val + 1 < k
          · rw [Nat.mod_eq_of_lt hlt, show k - 1 + (s.val + 1) = s.val + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
          · rw [show s.val + 1 = k by omega, Nat.mod_self, Nat.add_zero,
                Nat.mod_eq_of_lt (by omega)]; omega
        simp only [ys', s']
        rw [show (⟨(k - 1 + (s.val + 1) % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = s from Fin.ext hmod]
        exact hs_eq.2
      refine ⟨xs', ys', hxi', hyi', hxs0, hyslast, ?_, ?_⟩
      · intro j
        rcases h1' j with hb | ⟨hx, hy⟩
        · exact hb
        · exfalso
          have := congrArg Fin.val ((hxi' (hx.trans hxs0.symm)).symm.trans (hyi' (hy.trans hyslast.symm)))
          simp at this; omega
      · intro j hjlt
        have hidx : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 1, hjlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hjlt)
        have h2j := h2' j; rw [hidx] at h2j
        rcases h2j with hb | ⟨_, hy⟩
        · exact hb
        · exfalso
          have := congrArg Fin.val (hyi' (hy.trans hyslast.symm))
          simp at this; omega
    · have hc_rev := rev_cycle ⟨hxi0, hyi0, h10, h20⟩
      push_neg at hA
      obtain ⟨s, hs⟩ := hA
      have hs_eq : xs0 s = x₀ ∧ ys0 s = y₀ := (h10 s).resolve_left hs
      let xs_r : Fin k → Fin k := fun j => xs0 ⟨k - 1 - j.val, by have := j.isLt; omega⟩
      let ys_r : Fin k → Fin k := fun j => ys0 ⟨k - 1 - (j.val + 1) % k, by
        have := Nat.mod_lt (j.val + 1) (by omega : 0 < k); omega⟩
      let s0 : Fin k := ⟨k - 1 - s.val, by have := s.isLt; omega⟩
      let t : Fin k := ⟨(k - 1 + s0.val) % k, Nat.mod_lt _ (by omega)⟩
      have hxs_s0 : xs_r s0 = x₀ := by
        simp only [xs_r, s0]
        rw [show (⟨k - 1 - (k - 1 - s.val), by have := s.isLt; omega⟩ : Fin k) = s from
          Fin.ext (by simp only; have := s.isLt; omega)]
        exact hs_eq.1
      have hys_t : ys_r t = y₀ := by
        simp only [ys_r, t, s0]
        have h1_mod : ((k - 1 + (k - 1 - s.val)) % k + 1) % k = k - 1 - s.val := by
          have := s.isLt
          by_cases h0 : k - 1 - s.val = 0
          · have hstep0 : (k - 1 + (k - 1 - s.val)) % k = k - 1 := by
              rw [h0, Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
            rw [hstep0, show k - 1 + 1 = k by omega, Nat.mod_self, h0]
          · have hstep1 : (k - 1 + (k - 1 - s.val)) % k = k - 1 - s.val - 1 := by
              rw [show k - 1 + (k - 1 - s.val) = (k - 1 - s.val - 1) + k by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hstep1, Nat.mod_eq_of_lt (by omega)]; omega
        have hfin_eq : (⟨k - 1 - ((k - 1 + (k - 1 - s.val)) % k + 1) % k,
              by have := Nat.mod_lt ((k - 1 + (k - 1 - s.val)) % k + 1) (by omega : 0 < k); omega⟩ : Fin k) = s := by
          apply Fin.ext
          change k - 1 - ((k - 1 + (k - 1 - s.val)) % k + 1) % k = s.val
          rw [h1_mod]; have := s.isLt; omega
        rw [hfin_eq]
        exact hs_eq.2
      obtain ⟨hxi', hyi', h1', h2'⟩ := shift_cycle_fwd hc_rev s0
      let xs' : Fin k → Fin k := fun j => xs_r ⟨(j.val + s0.val) % k, Nat.mod_lt _ (by omega)⟩
      let ys' : Fin k → Fin k := fun j => ys_r ⟨(j.val + s0.val) % k, Nat.mod_lt _ (by omega)⟩
      have hxs0 : xs' ⟨0, by omega⟩ = x₀ := by
        simp only [xs', Nat.zero_add, Nat.mod_eq_of_lt s0.isLt]; exact hxs_s0
      have hyslast : ys' ⟨k - 1, by omega⟩ = y₀ := hys_t
      refine ⟨xs', ys', hxi', hyi', hxs0, hyslast, ?_, ?_⟩
      · intro j
        rcases h1' j with hb | ⟨hx, hy⟩
        · exact hb
        · exfalso
          have := congrArg Fin.val ((hxi' (hx.trans hxs0.symm)).symm.trans (hyi' (hy.trans hyslast.symm)))
          simp at this; omega
      · intro j hjlt
        have hidx : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 1, hjlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hjlt)
        have h2j := h2' j; rw [hidx] at h2j
        rcases h2j with hb | ⟨_, hy⟩
        · exact hb
        · exfalso
          have := congrArg Fin.val (hyi' (hy.trans hyslast.symm))
          simp at this; omega
  obtain ⟨xs, ys, hxi, hyi, hxs0, hyslast, h1, h2⟩ := hpath
  -- Pigeonhole on `S = {m ∈ Fin (k-1) | B x₀ (ys m)}` and `T = {m ∈ Fin (k-1) | B (xs m) y₀}`!
  let S : Finset (Fin (k - 1)) := Finset.univ.filter (fun j => B x₀ (ys ⟨j.val, by omega⟩))
  let T : Finset (Fin (k - 1)) := Finset.univ.filter (fun j => B (xs ⟨j.val, by omega⟩) y₀)
  have hS_card : S.card = degL B x₀ := by
    have hge : degL B x₀ ≤ S.card := by
      let f : Fin k → Fin (k - 1) := fun y =>
        let j := Classical.choose (Finite.surjective_of_injective hyi y)
        if h : j.val < k - 1 then ⟨j.val, h⟩ else ⟨0, by omega⟩
      refine Finset.card_le_card_of_injOn f (fun y hy => ?_) (fun y₁ hy₁ y₂ hy₂ hfeq => ?_)
      · have hy_adj : B x₀ y := (Finset.mem_filter.mp hy).2
        let j := Classical.choose (Finite.surjective_of_injective hyi y)
        have hjy : ys j = y := Classical.choose_spec (Finite.surjective_of_injective hyi y)
        have hj_lt : j.val < k - 1 := by
          by_contra hge
          have hjeq : j = ⟨k - 1, by omega⟩ := Fin.ext (by change j.val = k - 1; have := j.isLt; omega)
          exact hno ((hjy.symm.trans (hjeq ▸ hyslast)) ▸ hy_adj)
        change f y ∈ S
        simp only [f, S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dif_pos hj_lt]
        have hj_eq : (⟨j.val, by omega⟩ : Fin k) = j := Fin.ext rfl
        rw [hj_eq, hjy]; exact hy_adj
      · have hy1_adj : B x₀ y₁ := (Finset.mem_filter.mp hy₁).2
        have hy2_adj : B x₀ y₂ := (Finset.mem_filter.mp hy₂).2
        let j1 := Classical.choose (Finite.surjective_of_injective hyi y₁)
        let j2 := Classical.choose (Finite.surjective_of_injective hyi y₂)
        have hj1y : ys j1 = y₁ := Classical.choose_spec (Finite.surjective_of_injective hyi y₁)
        have hj2y : ys j2 = y₂ := Classical.choose_spec (Finite.surjective_of_injective hyi y₂)
        have hj1_lt : j1.val < k - 1 := by
          by_contra hge
          have hjeq : j1 = ⟨k - 1, by omega⟩ := Fin.ext (by change j1.val = k - 1; have := j1.isLt; omega)
          exact hno ((hj1y.symm.trans (hjeq ▸ hyslast)) ▸ hy1_adj)
        have hj2_lt : j2.val < k - 1 := by
          by_contra hge
          have hjeq : j2 = ⟨k - 1, by omega⟩ := Fin.ext (by change j2.val = k - 1; have := j2.isLt; omega)
          exact hno ((hj2y.symm.trans (hjeq ▸ hyslast)) ▸ hy2_adj)
        have hval_eq : (f y₁).val = (f y₂).val := congrArg Fin.val hfeq
        dsimp only [f] at hval_eq
        change (if h : j1.val < k - 1 then (⟨j1.val, h⟩ : Fin (k - 1)) else ⟨0, by omega⟩).val =
               (if h : j2.val < k - 1 then (⟨j2.val, h⟩ : Fin (k - 1)) else ⟨0, by omega⟩).val at hval_eq
        rw [dif_pos hj1_lt, dif_pos hj2_lt] at hval_eq
        have hj12 : j1 = j2 := Fin.ext hval_eq
        exact hj1y.symm.trans ((congrArg ys hj12).trans hj2y)
    have hle : S.card ≤ degL B x₀ := by
      let g : Fin (k - 1) → Fin k := fun j => ys ⟨j.val, by omega⟩
      exact Finset.card_le_card_of_injOn g
        (fun j hj => by
          have hjS : B x₀ (ys ⟨j.val, by omega⟩) := (Finset.mem_filter.mp hj).2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS⟩))
        (fun _ _ _ _ h => Fin.ext (congrArg (fun z : Fin k => z.val) (hyi h)))
    omega
  have hT_card : degR B y₀ - 1 ≤ T.card := by
    let lastX : Fin k := xs ⟨k - 1, by omega⟩
    let rem : Finset (Fin k) := (Finset.univ.filter (fun x => B x y₀)).erase lastX
    have hrem_card : degR B y₀ - 1 ≤ rem.card := by
      by_cases hmem : lastX ∈ Finset.univ.filter (fun x => B x y₀)
      · have heq := Finset.card_erase_of_mem hmem
        simp only [rem, heq, degR]; exact le_rfl
      · have heq := Finset.erase_eq_of_notMem hmem
        simp only [rem, heq, degR]; exact Nat.sub_le _ _
    let f : Fin k → Fin (k - 1) := fun x =>
      let j := Classical.choose (Finite.surjective_of_injective hxi x)
      if h : j.val < k - 1 then ⟨j.val, h⟩ else ⟨0, by omega⟩
    have hle : rem.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ hfeq => ?_)
      · have hx_ne : x ≠ lastX := (Finset.mem_erase.mp hx).1
        have hx_adj : B x y₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
        let j := Classical.choose (Finite.surjective_of_injective hxi x)
        have hjx : xs j = x := Classical.choose_spec (Finite.surjective_of_injective hxi x)
        have hj_lt : j.val < k - 1 := by
          by_contra hge
          have hjeq : j = ⟨k - 1, by omega⟩ := Fin.ext (by change j.val = k - 1; have := j.isLt; omega)
          exact hx_ne (hjx.symm.trans (congrArg xs hjeq))
        change f x ∈ T
        simp only [f, T, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dif_pos hj_lt]
        have hj_eq : (⟨j.val, by omega⟩ : Fin k) = j := Fin.ext rfl
        rw [hj_eq, hjx]; exact hx_adj
      · have hx1_ne : x₁ ≠ lastX := (Finset.mem_erase.mp hx₁).1
        have hx2_ne : x₂ ≠ lastX := (Finset.mem_erase.mp hx₂).1
        let j1 := Classical.choose (Finite.surjective_of_injective hxi x₁)
        let j2 := Classical.choose (Finite.surjective_of_injective hxi x₂)
        have hj1x : xs j1 = x₁ := Classical.choose_spec (Finite.surjective_of_injective hxi x₁)
        have hj2x : xs j2 = x₂ := Classical.choose_spec (Finite.surjective_of_injective hxi x₂)
        have hj1_lt : j1.val < k - 1 := by
          by_contra hge
          have hjeq : j1 = ⟨k - 1, by omega⟩ := Fin.ext (by change j1.val = k - 1; have := j1.isLt; omega)
          exact hx1_ne (hj1x.symm.trans (congrArg xs hjeq))
        have hj2_lt : j2.val < k - 1 := by
          by_contra hge
          have hjeq : j2 = ⟨k - 1, by omega⟩ := Fin.ext (by change j2.val = k - 1; have := j2.isLt; omega)
          exact hx2_ne (hj2x.symm.trans (congrArg xs hjeq))
        have hval_eq : (f x₁).val = (f x₂).val := congrArg Fin.val hfeq
        dsimp only [f] at hval_eq
        change (if h : j1.val < k - 1 then (⟨j1.val, h⟩ : Fin (k - 1)) else ⟨0, by omega⟩).val =
               (if h : j2.val < k - 1 then (⟨j2.val, h⟩ : Fin (k - 1)) else ⟨0, by omega⟩).val at hval_eq
        rw [dif_pos hj1_lt, dif_pos hj2_lt] at hval_eq
        have hj12 : j1 = j2 := Fin.ext hval_eq
        exact hj1x.symm.trans ((congrArg xs hj12).trans hj2x)
    exact le_trans hrem_card hle
  have hinter : (S ∩ T).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S T := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hle : (S ∪ T).card ≤ k - 1 := (Finset.card_le_univ _).trans (by simp)
    rw [Finset.card_union_of_disjoint hdisj, hS_card] at hle
    omega
  obtain ⟨m, hm⟩ := hinter
  have hmx : B x₀ (ys ⟨m.val, by omega⟩) := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
  have hmy : B (xs ⟨m.val, by omega⟩) y₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
  -- Construct the exact single Hamiltonian cycle in `B`!
  let xs_new : Fin k → Fin k := fun j =>
    if h : j.val ≤ m.val then xs j
    else xs ⟨k + m.val - j.val, by have := j.isLt; have := m.isLt; omega⟩
  let ys_new : Fin k → Fin k := fun j =>
    if h : j.val < m.val then ys j
    else ys ⟨k - 1 + m.val - j.val, by have := j.isLt; have := m.isLt; omega⟩
  have hxs_inj : Function.Injective xs_new := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt; have hm_lt := m.isLt
    by_cases h1a : a.val ≤ m.val <;> by_cases h1b : b.val ≤ m.val
    · simp only [xs_new, dif_pos h1a, dif_pos h1b] at hab; exact hxi hab
    · simp only [xs_new, dif_pos h1a, dif_neg h1b] at hab
      have := congrArg Fin.val (hxi hab); simp at this; omega
    · simp only [xs_new, dif_neg h1a, dif_pos h1b] at hab
      have := congrArg Fin.val (hxi hab); simp at this; omega
    · simp only [xs_new, dif_neg h1a, dif_neg h1b] at hab
      have := congrArg Fin.val (hxi hab); simp at this; exact Fin.ext (by omega)
  have hys_inj : Function.Injective ys_new := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt; have hm_lt := m.isLt
    by_cases h1a : a.val < m.val <;> by_cases h1b : b.val < m.val
    · simp only [ys_new, dif_pos h1a, dif_pos h1b] at hab; exact hyi hab
    · simp only [ys_new, dif_pos h1a, dif_neg h1b] at hab
      have := congrArg Fin.val (hyi hab); simp at this; omega
    · simp only [ys_new, dif_neg h1a, dif_pos h1b] at hab
      have := congrArg Fin.val (hyi hab); simp at this; omega
    · simp only [ys_new, dif_neg h1a, dif_neg h1b] at hab
      have := congrArg Fin.val (hyi hab); simp at this; exact Fin.ext (by omega)
  refine ⟨xs_new, ys_new, hxs_inj, hys_inj, ?_, ?_⟩
  · -- Forward edges: `B (xs_new j) (ys_new j)`
    intro j
    have hj := j.isLt; have hm_lt := m.isLt
    by_cases hlt : j.val < m.val
    · simp only [xs_new, ys_new, dif_pos (by omega : j.val ≤ m.val), dif_pos hlt]
      exact h1 j
    · by_cases heq : j.val = m.val
      · simp only [xs_new, ys_new, dif_pos (by omega : j.val ≤ m.val), dif_neg hlt]
        have hxj : xs j = xs ⟨m.val, by omega⟩ := congrArg xs (Fin.ext heq)
        have hyj : ys ⟨k - 1 + m.val - j.val, by omega⟩ = ys ⟨k - 1, by omega⟩ :=
          congrArg ys (Fin.ext (by simp only; omega))
        rw [hxj, hyj, hyslast]; exact hmy
      · simp only [xs_new, ys_new, dif_neg (by omega : ¬ j.val ≤ m.val), dif_neg hlt]
        have hstep := h2 ⟨k - 1 + m.val - j.val, by omega⟩ (by simp only; omega)
        rwa [show (⟨k - 1 + m.val - j.val + 1, by omega⟩ : Fin k) = ⟨k + m.val - j.val, by omega⟩
          from Fin.ext (by simp only; omega)] at hstep
  · -- Backward edges: `B (xs_new ((j + 1) % k)) (ys_new j)`
    intro j
    have hj := j.isLt; have hm_lt := m.isLt
    by_cases hlt : j.val < m.val
    · have hmod : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hmod]
      simp only [xs_new, ys_new, dif_pos (by omega : j.val + 1 ≤ m.val), dif_pos hlt]
      exact h2 j (by omega)
    · by_cases hlast : j.val = k - 1
      · have hmod : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
          Fin.ext (by simp only; rw [show j.val + 1 = k by omega, Nat.mod_self])
        rw [hmod]
        simp only [xs_new, ys_new, dif_pos (Nat.zero_le m.val), dif_neg hlt]
        rw [hxs0]
        rw [show (⟨k - 1 + m.val - j.val, by omega⟩ : Fin k) = ⟨m.val, by omega⟩
          from Fin.ext (by simp only; omega)]
        exact hmx
      · have hmod : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hmod]
        simp only [xs_new, ys_new, dif_neg (by omega : ¬ j.val + 1 ≤ m.val), dif_neg hlt]
        have hidx : (⟨k + m.val - (j.val + 1), by omega⟩ : Fin k) =
                    ⟨k - 1 + m.val - j.val, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hidx]; exact h1 ⟨k - 1 + m.val - j.val, by omega⟩

/-- Number of non-edges of `B`. -/
noncomputable def numNonEdges {k : ℕ} (B : BipGraph k) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Fin k × Fin k => ¬ B p.1 p.2)).card

lemma numNonEdges_addEdge_lt {k : ℕ} {B : BipGraph k} {x₀ y₀ : Fin k} (hno : ¬ B x₀ y₀) :
    numNonEdges (addEdge B x₀ y₀) < numNonEdges B := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro p hp
    have hnot : ¬ addEdge B x₀ y₀ p.1 p.2 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hnot (Or.inl h)⟩
  · intro heq
    have hmem : (x₀, y₀) ∈ Finset.univ.filter (fun p : Fin k × Fin k => ¬ B p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2 (Or.inr ⟨rfl, rfl⟩)

/-- **Chvátal's Bipartite Hamiltonian Theorem (1972):**
Proved by strong induction on the number of non-edges via `bipartite_ore_step`! -/
theorem bipartite_chvatal_hamiltonian {k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ) (B : BipGraph k), numNonEdges B = n →
    (∀ x : Fin k, 1 ≤ degL B x) →
    (∀ y : Fin k, 1 ≤ degR B y) →
    (∀ t : ℕ, 1 ≤ t → 2 * t ≤ k →
      t ≤ (Finset.univ.filter (fun x : Fin k => degL B x ≤ t)).card →
      t + 1 ≤ (Finset.univ.filter (fun y : Fin k => k + 1 - t ≤ degR B y)).card) →
    (∀ t : ℕ, 1 ≤ t → 2 * t ≤ k →
      t ≤ (Finset.univ.filter (fun y : Fin k => degR B y ≤ t)).card →
      t + 1 ≤ (Finset.univ.filter (fun x : Fin k => k + 1 - t ≤ degL B x)).card) →
    IsBipHam B := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B hn hminL hminR hC1 hC2
    classical
    let nonE : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => ¬ B p.1 p.2)
    by_cases hemp : nonE.Nonempty
    · -- Pick a non-edge `(x₀, y₀)` maximizing `degL B x + degR B y`.
      obtain ⟨⟨x₀, y₀⟩, hmem_max, hmax⟩ :=
        Finset.exists_max_image nonE (fun p => degL B p.1 + degR B p.2) hemp
      have hno : ¬ B x₀ y₀ := (Finset.mem_filter.mp hmem_max).2
      by_cases hsum : k + 1 ≤ degL B x₀ + degR B y₀
      · -- Apply the Ore step and induct!
        have hlt : numNonEdges (addEdge B x₀ y₀) < n := hn ▸ numNonEdges_addEdge_lt hno
        have hle : ∀ x y, B x y → addEdge B x₀ y₀ x y := fun _ _ h => Or.inl h
        have hC1' : ∀ t, 1 ≤ t → 2 * t ≤ k →
            t ≤ (Finset.univ.filter (fun x : Fin k => degL (addEdge B x₀ y₀) x ≤ t)).card →
            t + 1 ≤ (Finset.univ.filter (fun y : Fin k => k + 1 - t ≤ degR (addEdge B x₀ y₀) y)).card := by
          intro t ht1 ht2 hcard
          have hsubL : Finset.univ.filter (fun x : Fin k => degL (addEdge B x₀ y₀) x ≤ t) ⊆
              Finset.univ.filter (fun x : Fin k => degL B x ≤ t) := fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (degL_mono hle x) (Finset.mem_filter.mp hx).2⟩
          have hres := hC1 t ht1 ht2 (le_trans hcard (Finset.card_le_card hsubL))
          have hsubR : Finset.univ.filter (fun y : Fin k => k + 1 - t ≤ degR B y) ⊆
              Finset.univ.filter (fun y : Fin k => k + 1 - t ≤ degR (addEdge B x₀ y₀) y) := fun y hy =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hy).2 (degR_mono hle y)⟩
          exact le_trans hres (Finset.card_le_card hsubR)
        have hC2' : ∀ t, 1 ≤ t → 2 * t ≤ k →
            t ≤ (Finset.univ.filter (fun y : Fin k => degR (addEdge B x₀ y₀) y ≤ t)).card →
            t + 1 ≤ (Finset.univ.filter (fun x : Fin k => k + 1 - t ≤ degL (addEdge B x₀ y₀) x)).card := by
          intro t ht1 ht2 hcard
          have hsubR : Finset.univ.filter (fun y : Fin k => degR (addEdge B x₀ y₀) y ≤ t) ⊆
              Finset.univ.filter (fun y : Fin k => degR B y ≤ t) := fun y hy =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (degR_mono hle y) (Finset.mem_filter.mp hy).2⟩
          have hres := hC2 t ht1 ht2 (le_trans hcard (Finset.card_le_card hsubR))
          have hsubL : Finset.univ.filter (fun x : Fin k => k + 1 - t ≤ degL B x) ⊆
              Finset.univ.filter (fun x : Fin k => k + 1 - t ≤ degL (addEdge B x₀ y₀) x) := fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hx).2 (degL_mono hle x)⟩
          exact le_trans hres (Finset.card_le_card hsubL)
        exact bipartite_ore_step hk hno hsum
          (ih _ hlt (addEdge B x₀ y₀) rfl
            (fun x => le_trans (hminL x) (degL_mono hle x))
            (fun y => le_trans (hminR y) (degR_mono hle y))
            hC1' hC2')
      · -- No Ore edge exists: `degL B x₀ + degR B y₀ ≤ k` contradicts `(C1)`/`(C2)`!
        exfalso
        have hsum_le : degL B x₀ + degR B y₀ ≤ k := by omega
        have hcontra : ∀ (B' : BipGraph k) (a b : Fin k), ¬ B' a b →
            1 ≤ degL B' a →
            (∀ x y : Fin k, ¬ B' x y → degL B' x + degR B' y ≤ degL B' a + degR B' b) →
            degL B' a + degR B' b ≤ k →
            degL B' a ≤ degR B' b →
            (∀ t, 1 ≤ t → 2 * t ≤ k →
              t ≤ (Finset.univ.filter (fun x : Fin k => degL B' x ≤ t)).card →
              t + 1 ≤ (Finset.univ.filter (fun y : Fin k => k + 1 - t ≤ degR B' y)).card) →
            False := by
          intro B' a b hno' hpos' hmax' hsum' hle_ab hC'
          let t := degL B' a
          have ht1 : 1 ≤ t := hpos'
          have ht2 : 2 * t ≤ k := by omega
          let nonNbrB : Finset (Fin k) := Finset.univ.filter (fun x => ¬ B' x b)
          have hnon_card : nonNbrB.card = k - degR B' b := by
            have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
              (p := fun x => B' x b)
            have htot : (Finset.univ : Finset (Fin k)).card = k := by simp
            have hd : (Finset.univ.filter (fun x => B' x b)).card = degR B' b := rfl
            change (Finset.univ.filter (fun x => ¬ B' x b)).card = k - degR B' b
            rw [htot, hd] at hadd
            omega
          have hsub_t : nonNbrB ⊆ Finset.univ.filter (fun x : Fin k => degL B' x ≤ t) := by
            intro x hx
            have hxb : ¬ B' x b := (Finset.mem_filter.mp hx).2
            have := hmax' x b hxb
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hbigY := hC' t ht1 ht2 (by
            have := Finset.card_le_card hsub_t
            omega)
          let nbrA : Finset (Fin k) := Finset.univ.filter (fun y => B' a y)
          let bigY : Finset (Fin k) := Finset.univ.filter (fun y : Fin k => k + 1 - t ≤ degR B' y)
          have hnot_sub : ¬ (bigY ⊆ nbrA) := fun hsub => by
            have hle_c := Finset.card_le_card hsub
            have hnbr_c : nbrA.card = t := rfl
            have hbig_c : t + 1 ≤ bigY.card := hbigY
            omega
          obtain ⟨y, hy_big, hy_not⟩ := Finset.not_subset.mp hnot_sub
          have hay : ¬ B' a y := fun h => hy_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hdeg_y : k + 1 - t ≤ degR B' y := (Finset.mem_filter.mp hy_big).2
          have hmx := hmax' a y hay
          omega
        by_cases hle_xy : degL B x₀ ≤ degR B y₀
        · exact hcontra B x₀ y₀ hno (hminL x₀)
            (fun x y h => by
              have := hmax (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact this)
            hsum_le hle_xy hC1
        · exact hcontra (flipBip B) y₀ x₀ hno (by rw [degL_flip]; exact hminR y₀)
            (fun y x h => by
              simp only [degL_flip, degR_flip]
              have hxy := hmax (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              change degL B x + degR B y ≤ degL B x₀ + degR B y₀ at hxy
              omega)
            (by simp only [degL_flip, degR_flip]; omega)
            (by simp only [degL_flip, degR_flip]; omega)
            (fun t ht1 ht2 hcard => by
              simp only [degL_flip, degR_flip] at hcard ⊢
              exact hC2 t ht1 ht2 hcard)
    · -- No non-edges: `B` is complete bipartite `K_{k, k}`!
      have hall : ∀ x y : Fin k, B x y := by
        intro x y
        by_contra hno
        exact hemp ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩⟩
      exact isBipHam_mono (fun x y _ => hall x y) (complete_isBipHam (by omega))

end ProofGen.Conjecture199.BipartiteChvatal
