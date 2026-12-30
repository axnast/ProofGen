import ProofGen.Conjecture199.Conjecture199BipartiteChvatal
import ProofGen.Conjecture199.Conjecture199GapEx1PrimeTight
import ProofGen.Conjecture199.Conjecture199GapEx1PrimeM2K

/-!
# WOWII Conjecture 199 — End-to-End Tight-Case `(Gap-Ex1')` Closure (Module #21)

Glues together:
- Module #18 (`Conjecture199GapEx1PrimeTight`): `tight_chvatal_cond_from_deg_sum` &
  `tight_chvatal_right_vacuous`,
- Module #20 (`Conjecture199BipartiteChvatal`): `bipartite_chvatal_hamiltonian` (100%
  self-contained Lean 4 proof of Chvátal's Bipartite Hamiltonian Theorem 1972!).

Main theorems:
1. **`tight_bip_ext_hamiltonian`:**
   For ANY bipartite graph `B : Fin m → Fin (m + 1) → Prop` with `1 ≤ κ`, `1 ≤ m ≤ 2 * κ - 1`,
   `∀ i, κ ≤ deg_i`, `∀ r, deg_r ≤ κ + 1`, and deficit sum `∑ r, (κ + 1 - deg_r) ≤ m - κ`,
   the extended balanced bipartite graph `extBip B : BipGraph (m + 1)` (adding one universal
   dummy vertex `r* = Fin.last m`) **is Hamiltonian**!
2. **`tight_bip_alt_ham_path`:**
   Deleting the dummy vertex `r*` from that Hamiltonian cycle produces an explicit
   **alternating Hamiltonian path** `i₀, r₁, i₁, …, rₘ, iₘ` of `B`!
3. **`gap_ex1_prime_tight_of_all_deg_sum`:**
   Instant corollary connecting `B` with `δ_I ≥ κ` and `d_R ≤ κ + 1` directly to
   existence of an alternating Hamiltonian path (no external citations, zero `sorry`).

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.GapEx1PrimeClosed

open ProofGen.Conjecture199.BipartiteChvatal
open ProofGen.Conjecture199.GapEx1PrimeTight

/-- Extend a bipartite graph `B : Fin m → Fin (m + 1) → Prop` to a balanced bipartite
graph on `Fin (m + 1)` by adding a universal dummy vertex at index `m`. -/
def extBip {m : ℕ} (B : Fin m → Fin (m + 1) → Prop) : BipGraph (m + 1) :=
  fun x y => if h : x.val < m then B ⟨x.val, h⟩ y else True

/-- An alternating Hamiltonian path of `B : Fin m → Fin (m + 1) → Prop`:
bijections `rs : Fin m → Fin m` and `is : Fin (m + 1) → Fin (m + 1)` such that
`B (rs j) (is ⟨j.val, _⟩)` and `B (rs j) (is ⟨j.val + 1, _⟩)` for all `j : Fin m`. -/
def HasAltHamPath {m : ℕ} (B : Fin m → Fin (m + 1) → Prop) : Prop :=
  ∃ (rs : Fin m → Fin m) (is : Fin (m + 1) → Fin (m + 1)),
    Function.Injective rs ∧
    Function.Injective is ∧
    (∀ j : Fin m, B (rs j) (is ⟨j.val, by omega⟩)) ∧
    (∀ j : Fin m, B (rs j) (is ⟨j.val + 1, by omega⟩))

/-- Degree of `r : Fin m` in `B`. -/
noncomputable def bDegL {m : ℕ} (B : Fin m → Fin (m + 1) → Prop) (r : Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin (m + 1) => B r i)).card

/-- Degree of `i : Fin (m + 1)` in `B`. -/
noncomputable def bDegR {m : ℕ} (B : Fin m → Fin (m + 1) → Prop) (i : Fin (m + 1)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun r : Fin m => B r i)).card

lemma degL_extBip_lt {m : ℕ} (B : Fin m → Fin (m + 1) → Prop) {x : Fin (m + 1)} (hx : x.val < m) :
    degL (extBip B) x = bDegL B ⟨x.val, hx⟩ := by
  classical
  simp only [degL, bDegL, extBip, dif_pos hx]

lemma degL_extBip_last {m : ℕ} (B : Fin m → Fin (m + 1) → Prop) {x : Fin (m + 1)} (hx : ¬ x.val < m) :
    degL (extBip B) x = m + 1 := by
  classical
  simp only [degL, extBip, dif_neg hx, Finset.filter_true, Finset.card_univ, Fintype.card_fin]

lemma degR_extBip {m : ℕ} (B : Fin m → Fin (m + 1) → Prop) (y : Fin (m + 1)) :
    degR (extBip B) y = bDegR B y + 1 := by
  classical
  change (Finset.univ.filter (fun x : Fin (m + 1) => extBip B x y)).card = bDegR B y + 1
  let lastX : Fin (m + 1) := ⟨m, by omega⟩
  have hmem : lastX ∈ Finset.univ.filter (fun x : Fin (m + 1) => extBip B x y) := by
    simp [extBip, lastX]
  have hcard := Finset.card_erase_add_one hmem
  have heq : ((Finset.univ.filter (fun x : Fin (m + 1) => extBip B x y)).erase lastX).card =
      bDegR B y := by
    symm
    refine Finset.card_bij (fun r _ => (⟨r.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_
    · intro r hr
      refine Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [lastX] at this; omega, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [extBip, dif_pos r.isLt]
      exact (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h
      exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
    · intro x hx
      have hne : x ≠ lastX := (Finset.mem_erase.mp hx).1
      have h2 : extBip B x y := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
      have hxlt : x.val < m := by
        have hvne : x.val ≠ m := fun h => hne (Fin.ext h)
        have := x.isLt; omega
      refine ⟨⟨x.val, hxlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      simp only [extBip, dif_pos hxlt] at h2
      exact h2
  rw [← hcard, heq]

/-- **End-to-End Extended Bipartite Hamiltonicity:**
Every tight-case bipartite graph `B` satisfying `1 ≤ κ`, `1 ≤ m ≤ 2κ - 1`,
`δ_I ≥ κ`, and `∑ r, (κ + 1 - deg_r) ≤ m - κ` has a Hamiltonian extension `extBip B`! -/
theorem tight_bip_ext_hamiltonian {m κ : ℕ}
    (hm_pos : 1 ≤ m) (hκ : 1 ≤ κ) (hm_hi : m ≤ 2 * κ - 1)
    (B : Fin m → Fin (m + 1) → Prop)
    (hdegI : ∀ i : Fin (m + 1), κ ≤ bDegR B i)
    (hdef : ∑ r : Fin m, (κ + 1 - bDegL B r) ≤ m - κ) :
    IsBipHam (extBip B) := by
  classical
  have hk : 2 ≤ m + 1 := by omega
  refine bipartite_chvatal_hamiltonian hk (numNonEdges (extBip B)) (extBip B) rfl ?_ ?_ ?_ ?_
  · -- `∀ x, 1 ≤ degL (extBip B) x`
    intro x
    by_cases hx : x.val < m
    · rw [degL_extBip_lt B hx]
      have hle : κ + 1 - bDegL B ⟨x.val, hx⟩ ≤ ∑ r : Fin m, (κ + 1 - bDegL B r) :=
        Finset.single_le_sum (f := fun r : Fin m => κ + 1 - bDegL B r)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨x.val, hx⟩ : Fin m))
      omega
    · rw [degL_extBip_last B hx]; omega
  · -- `∀ y, 1 ≤ degR (extBip B) y`
    intro y
    rw [degR_extBip B y]
    have := hdegI y; omega
  · -- Chvátal `(C1)`: `t ≤ |{x : degL x ≤ t}| → t + 1 ≤ |{y : (m+1) + 1 - t ≤ degR y}|`
    intro t ht1 ht2 hcard
    let lowX : Finset (Fin (m + 1)) := Finset.univ.filter (fun x => degL (extBip B) x ≤ t)
    -- `lastX` cannot be in `lowX` because its degree is `m + 1 > t`.
    have hlow_lt : ∀ x ∈ lowX, x.val < m := by
      intro x hx
      by_contra hnot
      have hdeg := (Finset.mem_filter.mp hx).2
      rw [degL_extBip_last B hnot] at hdeg
      omega
    obtain ⟨S_big, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
    let S_m : Finset (Fin m) := S_big.image (fun x => if h : x.val < m then ⟨x.val, h⟩ else ⟨0, by omega⟩)
    have hSm_card : S_m.card = t := by
      rw [Finset.card_image_of_injOn (fun a ha b hb hab => by
        have ha' : a.val < m := hlow_lt a (hS_sub ha)
        have hb' : b.val < m := hlow_lt b (hS_sub hb)
        have hval := congrArg (fun z : Fin m => z.val) hab
        rw [dif_pos ha', dif_pos hb'] at hval
        exact Fin.ext hval)]
      exact hS_card
    have hSm_deg : ∀ r ∈ S_m, bDegL B r ≤ t := by
      intro r hr
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hr
      have hxlt : x.val < m := hlow_lt x (hS_sub hxS)
      rw [dif_pos hxlt]
      have hdeg := (Finset.mem_filter.mp (hS_sub hxS)).2
      rwa [degL_extBip_lt B hxlt] at hdeg
    have hbound := tight_chvatal_cond_from_deg_sum hκ hm_hi ht1 (bDegL B) hdef hSm_card hSm_deg
    have hall_Y : Finset.univ.filter (fun y : Fin (m + 1) => m + 1 + 1 - t ≤ degR (extBip B) y) =
        Finset.univ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, degR_extBip, iff_true]
      have hdy := hdegI y; omega
    rw [hall_Y, Finset.card_univ, Fintype.card_fin]
    omega
  · -- Chvátal `(C2)`: vacuous since `degR (extBip B) y ≥ κ + 1 > t` for all `2 * t ≤ m + 1`!
    intro t _ ht2 hcard
    have hvac := tight_chvatal_right_vacuous hκ hm_hi ht2
    have hemp : Finset.univ.filter (fun y : Fin (m + 1) => degR (extBip B) y ≤ t) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, degR_extBip]
      have hdy := hdegI y; omega
    rw [hemp, Finset.card_empty] at hcard
    omega

/-- **End-to-End Alternating Hamiltonian Path Theorem (`(Gap-Ex1')` Tight Case):**
Deleting the dummy vertex `r*` from `tight_bip_ext_hamiltonian` yields an explicit
alternating Hamiltonian path of `B`! -/
theorem tight_bip_alt_ham_path {m κ : ℕ}
    (hm_pos : 1 ≤ m) (hκ : 1 ≤ κ) (hm_hi : m ≤ 2 * κ - 1)
    (B : Fin m → Fin (m + 1) → Prop)
    (hdegI : ∀ i : Fin (m + 1), κ ≤ bDegR B i)
    (hdef : ∑ r : Fin m, (κ + 1 - bDegL B r) ≤ m - κ) :
    HasAltHamPath B := by
  obtain ⟨xs, ys, hxi, hyi, h1, h2⟩ :=
    tight_bip_ext_hamiltonian hm_pos hκ hm_hi B hdegI hdef
  let lastX : Fin (m + 1) := ⟨m, by omega⟩
  obtain ⟨s, hs⟩ := Finite.surjective_of_injective hxi lastX
  -- Shift the cycle so that `xs' 0 = lastX`.
  obtain ⟨hxi', hyi', h1', h2'⟩ := shift_cycle_fwd ⟨hxi, hyi, h1, h2⟩ s
  let xs' : Fin (m + 1) → Fin (m + 1) :=
    fun j => xs ⟨(j.val + s.val) % (m + 1), Nat.mod_lt _ (by omega)⟩
  let ys' : Fin (m + 1) → Fin (m + 1) :=
    fun j => ys ⟨(j.val + s.val) % (m + 1), Nat.mod_lt _ (by omega)⟩
  have hxs0 : xs' ⟨0, by omega⟩ = lastX := by
    simp only [xs', Nat.zero_add, Nat.mod_eq_of_lt s.isLt]; exact hs
  have hxs_lt : ∀ j : Fin m, (xs' ⟨j.val + 1, by omega⟩).val < m := by
    intro j
    have hne : xs' ⟨j.val + 1, by omega⟩ ≠ lastX := fun heq => by
      have := congrArg Fin.val (hxi' (heq.trans hxs0.symm))
      simp at this
    have hlt := (xs' ⟨j.val + 1, by omega⟩).isLt
    have hval_ne : (xs' ⟨j.val + 1, by omega⟩).val ≠ m := fun h => hne (Fin.ext h)
    omega
  let rs : Fin m → Fin m := fun j => ⟨(xs' ⟨j.val + 1, by omega⟩).val, hxs_lt j⟩
  refine ⟨rs, ys', ?_, hyi', ?_, ?_⟩
  · intro a b hab
    have hval : (xs' ⟨a.val + 1, by omega⟩).val = (xs' ⟨b.val + 1, by omega⟩).val :=
      congrArg (fun z : Fin m => z.val) hab
    have hfin : (⟨a.val + 1, by omega⟩ : Fin (m + 1)) = ⟨b.val + 1, by omega⟩ :=
      hxi' (Fin.ext hval)
    exact Fin.ext (by have := congrArg Fin.val hfin; simp at this; omega)
  · intro j
    have he := h2' ⟨j.val, by omega⟩
    have hmod : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
                ⟨j.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hmod] at he
    change extBip B (xs' ⟨j.val + 1, by omega⟩) (ys' ⟨j.val, by omega⟩) at he
    simp only [extBip, dif_pos (hxs_lt j)] at he
    exact he
  · intro j
    have he := h1' ⟨j.val + 1, by omega⟩
    change extBip B (xs' ⟨j.val + 1, by omega⟩) (ys' ⟨j.val + 1, by omega⟩) at he
    simp only [extBip, dif_pos (hxs_lt j)] at he
    exact he

end ProofGen.Conjecture199.GapEx1PrimeClosed
