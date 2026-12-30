import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjOrderTen

/-!
# WOWII Conjecture 199 — A.1: Universal `TreeLe G 4` Set-Family Dichotomy (Module #387)

Proves the **exact universal intersection law** for `N_I(r1)` and `N_I(r2)` across
**ALL** `TreeLe G 4` graphs (NO `2α = n`, NO `R = clique`, NO `κ` assumption needed!):

1. **`tree4_set_family_dichotomy`**:
   For ANY independent set `I` of a `TreeLe G 4` graph and ANY `r1, r2 ∉ I`:
   If `(N_I(r1) ∩ N_I(r2)).Nonempty`, then **ONE** of three holds:
   - **`N_I(r1) ⊆ N_I(r2)`**, OR
   - **`N_I(r2) ⊆ N_I(r1)`**, OR
   - **`G.Adj r1 r2 ∧ (N_I(r1) \ N_I(r2)).card = 1 ∧ (N_I(r2) \ N_I(r1)).card = 1`**!
   (Proof: if `¬ G.Adj r1 r2`, `b — r1 — a — r2 — d` is an induced `P₅`; else
   `double_star_priv_le_two_of_tree_le_4` gives `|P1| + |P2| ≤ 2`, forcing `|P1| = |P2| = 1`!)
2. **`tree4_nonadj_in_R_disjoint_or_subset`**:
   If `r1, r2 ∉ I` are **non-adjacent** (`¬ G.Adj r1 r2`), then:
   **`Disjoint (N_I(r1)) (N_I(r2)) ∨ N_I(r1) ⊆ N_I(r2) ∨ N_I(r2) ⊆ N_I(r1)`**!
3. **`tree4_adj_in_R_no_disjoint_ge_three`**:
   If `r1, r2 ∉ I` are **adjacent** (`G.Adj r1 r2`), and both `N_I(r1) \ N_I(r2)` and
   `N_I(r2) \ N_I(r1)` are nonempty, then **`|N_I(r1) \ N_I(r2)| = 1 ∧ |N_I(r2) \ N_I(r1)| = 1`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4SetFamily

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. Universal `TreeLe G 4` Set-Family Dichotomy (Module #387):**
For ANY independent set `I` and ANY `r1, r2 ∉ I` sharing a neighbor in `I`:
either one neighborhood contains the other, OR `r1 ~ r2` with both private sets of size `1`! -/
theorem tree4_set_family_dichotomy {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 : V} (hr1I : r1 ∉ I) (hr2I : r2 ∉ I)
    (hhit : (I.filter (G.Adj r1) ∩ I.filter (G.Adj r2)).Nonempty) :
    I.filter (G.Adj r1) ⊆ I.filter (G.Adj r2) ∨
    I.filter (G.Adj r2) ⊆ I.filter (G.Adj r1) ∨
    (G.Adj r1 r2 ∧
     (I.filter (G.Adj r1) \ I.filter (G.Adj r2)).card = 1 ∧
     (I.filter (G.Adj r2) \ I.filter (G.Adj r1)).card = 1) := by
  by_cases h12 : I.filter (G.Adj r1) ⊆ I.filter (G.Adj r2)
  · exact Or.inl h12
  · by_cases h21 : I.filter (G.Adj r2) ⊆ I.filter (G.Adj r1)
    · exact Or.inr (Or.inl h21)
    · right; right
      obtain ⟨a, ha_inter⟩ := hhit
      have haI : a ∈ I := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_inter).1).1
      have hr1a : G.Adj r1 a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_inter).1).2
      have hr2a : G.Adj r2 a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_inter).2).2
      obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp h12
      obtain ⟨d, hd2, hd1⟩ := Finset.not_subset.mp h21
      have hbI : b ∈ I := (Finset.mem_filter.mp hb1).1
      have hr1b : G.Adj r1 b := (Finset.mem_filter.mp hb1).2
      have hr2b : ¬ G.Adj r2 b := fun h => hb2 (Finset.mem_filter.mpr ⟨hbI, h⟩)
      have hdI : d ∈ I := (Finset.mem_filter.mp hd2).1
      have hr2d : G.Adj r2 d := (Finset.mem_filter.mp hd2).2
      have hr1d : ¬ G.Adj r1 d := fun h => hd1 (Finset.mem_filter.mpr ⟨hdI, h⟩)
      have hba : b ≠ a := fun h => hr2b (h ▸ hr2a)
      have hda : d ≠ a := fun h => hr1d (h ▸ hr1a)
      have hbd : b ≠ d := fun h => hr2b (h ▸ hr2d)
      have hr12_ne : r1 ≠ r2 := fun h => hr2b (h ▸ hr1b)
      have hr12 : G.Adj r1 r2 := by
        by_contra hnr12
        exact no_induced_p5_of_tree_le_4 htree
          (v0 := b) (v1 := r1) (v2 := a) (v3 := r2) (v4 := d)
          hr1b.symm hr1a hr2a.symm hr2d
          (fun h => hI hbI haI hba h)
          (fun h => hr2b h.symm)
          (fun h => hI hbI hdI hbd h)
          hnr12
          hr1d
          (fun h => hI haI hdI hda.symm h)
          (by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true]
            exact ⟨⟨fun h : b = r1 => hr1I (h ▸ hbI), hba,
                    fun h : b = r2 => hr2I (h ▸ hbI), hbd⟩,
                   ⟨fun h : r1 = a => hr1I (h ▸ haI), hr12_ne,
                    fun h : r1 = d => hr1I (h ▸ hdI)⟩,
                   ⟨fun h : a = r2 => hr2I (h ▸ haI), hda.symm⟩,
                   ⟨fun h : r2 = d => hr2I (h ▸ hdI), not_false⟩⟩)
      let P1 : Finset V := I.filter (G.Adj r1) \ I.filter (G.Adj r2)
      let P2 : Finset V := I.filter (G.Adj r2) \ I.filter (G.Adj r1)
      have hP1_pos : 1 ≤ P1.card := Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb1, hb2⟩⟩
      have hP2_pos : 1 ≤ P2.card := Finset.card_pos.mpr ⟨d, Finset.mem_sdiff.mpr ⟨hd2, hd1⟩⟩
      have hdisj : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
      have hsubI : P1 ∪ P2 ⊆ I :=
        Finset.union_subset
          ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))
          ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))
      have hle2 : P1.card + P2.card ≤ 2 :=
        double_star_priv_le_two_of_tree_le_4 htree hr12 hdisj
          (fun h => hr1I (hsubI h)) (fun h => hr2I (hsubI h))
          (fun x hx z hz hxz ha => hI (hsubI hx) (hsubI hz) hxz ha)
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2)
          (fun x hx h => (Finset.mem_sdiff.mp hx).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1, h⟩))
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2)
          (fun x hx h => (Finset.mem_sdiff.mp hx).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1, h⟩))
      exact ⟨hr12, (by omega : P1.card = 1), (by omega : P2.card = 1)⟩

/-- **2. Non-adjacent `r1, r2 ∉ I` are disjoint or nested (Module #387).** -/
theorem tree4_nonadj_in_R_disjoint_or_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 : V} (hr1I : r1 ∉ I) (hr2I : r2 ∉ I) (hnr12 : ¬ G.Adj r1 r2) :
    Disjoint (I.filter (G.Adj r1)) (I.filter (G.Adj r2)) ∨
    I.filter (G.Adj r1) ⊆ I.filter (G.Adj r2) ∨
    I.filter (G.Adj r2) ⊆ I.filter (G.Adj r1) := by
  by_cases hhit : (I.filter (G.Adj r1) ∩ I.filter (G.Adj r2)).Nonempty
  · rcases tree4_set_family_dichotomy htree hI hr1I hr2I hhit with h | h | ⟨hadj, _, _⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hnr12 hadj).elim
  · left
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.mp hhit

/-- **3. Adjacent incomparable `r1, r2 ∉ I` have both private sets of size `1` (Module #387).** -/
theorem tree4_adj_in_R_incomp_priv_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : TreeLe G 4)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {r1 r2 : V} (hr1I : r1 ∉ I) (hr2I : r2 ∉ I) (hr12 : G.Adj r1 r2)
    (h12 : ¬ I.filter (G.Adj r1) ⊆ I.filter (G.Adj r2))
    (h21 : ¬ I.filter (G.Adj r2) ⊆ I.filter (G.Adj r1)) :
    (I.filter (G.Adj r1) \ I.filter (G.Adj r2)).card = 1 ∧
    (I.filter (G.Adj r2) \ I.filter (G.Adj r1)).card = 1 := by
  obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp h12
  obtain ⟨d, hd2, hd1⟩ := Finset.not_subset.mp h21
  let P1 : Finset V := I.filter (G.Adj r1) \ I.filter (G.Adj r2)
  let P2 : Finset V := I.filter (G.Adj r2) \ I.filter (G.Adj r1)
  have hP1_pos : 1 ≤ P1.card := Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb1, hb2⟩⟩
  have hP2_pos : 1 ≤ P2.card := Finset.card_pos.mpr ⟨d, Finset.mem_sdiff.mpr ⟨hd2, hd1⟩⟩
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hsubI : P1 ∪ P2 ⊆ I :=
    Finset.union_subset
      ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))
      ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))
  have hle2 : P1.card + P2.card ≤ 2 :=
    double_star_priv_le_two_of_tree_le_4 htree hr12 hdisj
      (fun h => hr1I (hsubI h)) (fun h => hr2I (hsubI h))
      (fun x hx z hz hxz ha => hI (hsubI hx) (hsubI hz) hxz ha)
      (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2)
      (fun x hx h => (Finset.mem_sdiff.mp hx).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1, h⟩))
      (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2)
      (fun x hx h => (Finset.mem_sdiff.mp hx).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1, h⟩))
  exact ⟨(by omega : P1.card = 1), (by omega : P2.card = 1)⟩

end ProofGen.Conjecture199.Kappa3Tree4SetFamily
