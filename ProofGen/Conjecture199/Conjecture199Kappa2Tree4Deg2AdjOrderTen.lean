import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjBigBatch

/-!
# WOWII Conjecture 199 — A.1: Unconditional `10 ≤ |V|` Bound Across `|C1| = 1, G.Adj s1 s2` (Module #386)

Completes the order lower bound for `|C1| = 1, G.Adj s1 s2` even when **`pM.length = 0` (`b = c`)**:

1. **`deg2_adj_card_ge_ten`**:
   Whenever `2 ≤ pA.length` and `2 ≤ pB.length` (for **ANY** `pM`, including `b = c`!),
   `3 (pA) + 1 (pM) + 3 (pB) + 3 ({v, s1, s2}) =` **`10 ≤ Fintype.card V`**!
2. **`deg2_case5_b_eq_c_pA_length_ge_two`**:
   In Case 5 (`a~b ∧ c~d`) with `b = c`, since `x0` has NO neighbor in `{v, s1, s2, b, d, y0}`
   (`#350, #363, #367, #374`), `δ(G) ≥ 2` forces **`2 ≤ pA.length`** (and symmetrically
   **`2 ≤ pB.length`**) — hence **`10 ≤ Fintype.card V`**!
3. **`deg2_case5_card_ge_ten_of_deg2`**:
   Combines (1)–(2): in Case 5 with `b = c` and `δ(G) ≥ 2`, **`10 ≤ Fintype.card V`**!

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjOrderTen

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjBigBatch

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. Unconditional `10 ≤ Fintype.card V` whenever `2 ≤ pA.length` and `2 ≤ pB.length`
(works even when `b = c`!) (Module #386).** -/
theorem deg2_adj_card_ge_ten {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2) (hv1 : v ≠ s1) (hv2 : v ≠ s2)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB.support)
    (hlA : 2 ≤ pA.length) (hlB : 2 ≤ pB.length) :
    10 ≤ Fintype.card V := by
  let S : List V := [v, s1, s2] ++ pA.support ++ pM.support ++ pB.support
  have hnd_mid : ([v, s1, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [hv1, hv2],
      List.nodup_cons.mpr ⟨by simp [hs12], List.nodup_singleton s2⟩⟩
  have hnd_app : ∀ {X Y : List V}, (∀ x ∈ X, x ∉ Y) → X.Nodup → Y.Nodup → (X ++ Y).Nodup :=
    fun h hX hY => List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩
  have hndS : S.Nodup := by
    have h1 := hnd_app hdisjMB hndM hndB
    have h2 := hnd_app (fun x hx h => by
      rcases List.mem_append.mp h with hM | hB
      · exact hdisjAM x hx hM
      · exact hdisjAB x hx hB) hndA h1
    have h3 := hnd_app (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hA | h'
      · rcases hx with rfl | rfl | rfl <;>
          [exact hv_not.1 hA; exact hs1_not.1 hA; exact hs2_not.1 hA]
      · rcases List.mem_append.mp h' with hM | hB
        · rcases hx with rfl | rfl | rfl <;>
            [exact hv_not.2.1 hM; exact hs1_not.2.1 hM; exact hs2_not.2.1 hM]
        · rcases hx with rfl | rfl | rfl <;>
            [exact hv_not.2.2 hB; exact hs1_not.2.2 hB; exact hs2_not.2.2 hB]) hnd_mid h2
    simpa only [S, List.append_assoc] using h3
  have hcard : S.toFinset.card = pA.length + pM.length + pB.length + 6 := by
    rw [List.toFinset_card_of_nodup hndS]
    simp only [S, List.length_append, List.length_cons, List.length_nil, Walk.length_support]
    omega
  have hle : S.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- **2. Case 5 with `b = c`: `δ(G) ≥ 2` forces `2 ≤ pA.length` (Module #386).** -/
theorem deg2_case5_b_eq_c_pA_length_ge_two {G : SimpleGraph V}
    {x0 a : V} (pA : G.Walk x0 a)
    (hdeg2 : ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj x0 w1 ∧ G.Adj x0 w2)
    (hconf : ∀ w : V, G.Adj x0 w → w ∈ pA.support) :
    2 ≤ pA.length :=
  deg2_case3_pA_length_ge_two pA hdeg2 hconf

/-- **3. Case 5 with `b = c` and `δ(G) ≥ 2` implies `10 ≤ Fintype.card V` (Module #386).** -/
theorem deg2_case5_card_ge_ten_of_deg2 {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2) (hv1 : v ≠ s1) (hv2 : v ≠ s2)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB.support)
    (hdA : ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj x0 w1 ∧ G.Adj x0 w2)
    (hcA : ∀ w : V, G.Adj x0 w → w ∈ pA.support)
    (hdB : ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj y0 w1 ∧ G.Adj y0 w2)
    (hcB : ∀ w : V, G.Adj y0 w → w ∈ pB.support) :
    10 ≤ Fintype.card V :=
  deg2_adj_card_ge_ten pA pM pB hndA hndM hndB hs12 hv1 hv2
    hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not
    (deg2_case3_pA_length_ge_two pA hdA hcA)
    (deg2_case3_pB_length_ge_two pB hdB hcB)

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjOrderTen

