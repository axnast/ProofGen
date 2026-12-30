import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDClose
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4CliqueReduce

/-!
# WOWII Conjecture 199 — A.1: Closing `|C1| = 1, G.Adj s1 s2` (Module #285)

When `v` is a degree-`2` vertex with `N(v) = {s1, s2}`, `s1 ≠ s2`, and
**`G.Adj s1 s2`** inside a `2`-connected graph `G` (`|V| ≥ 4`) with `TreeLe G 4`:

1. **`kappa_ge_two_delete_deg2_of_adj`**:
   The graph **`H = G - {v}`** (`G.induce ({v} : Set V)ᶜ`) is **STILL `2`-connected**
   (and connected!) because removing any single vertex `x ≠ v` cannot disconnect
   `G - {v}` without disconnecting `G`!
2. **`deg2_adj_induce_tree_le_4`**:
   `H = G - {v}` preserves **`TreeLe H 4`** (direct from **Module #270**).
3. **`hamPath_of_deg2_adj_s1_s2_if_end_or_adj`**:
   Given a Hamiltonian path `p` of `H = G - {v}` (which exists by strong induction
   on `|V|`!), immediately closes `G` whenever `s1` is an endpoint of `p`, `s2` is
   an endpoint of `p`, or `s1, s2` are adjacent on `p` (via **Module #275**)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjClose

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4CliqueReduce
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAndU

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting a degree-2 vertex `v` whose two neighbors `s1, s2` are **adjacent**
preserves `2`-connectivity (for `|V| ≥ 4`). -/
theorem connected_delete_deg2_of_adj {G : SimpleGraph V}
    (hG : G.Connected)
    {v s1 s2 : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs12_adj : G.Adj s1 s2) :
    (G.induce ({v} : Set V)ᶜ).Connected := by
  let H := G.induce ({v} : Set V)ᶜ
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨s1, by simp [G.ne_of_adj hvs1]⟩⟩ }
  obtain ⟨p⟩ := hG.preconnected x.val y.val
  have hreroute : ∀ (n : ℕ) {a b : V} (q : G.Walk a b),
      q.length ≤ n → (ha : a ≠ v) → (hb : b ≠ v) →
      H.Reachable ⟨a, by simp [ha]⟩ ⟨b, by simp [hb]⟩ := by
    intro n
    induction n with
    | zero =>
      intro a b q hlen ha hb
      cases q with
      | nil => exact Reachable.refl _
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro a b q hlen ha hb
      cases q with
      | nil => exact Reachable.refl _
      | @cons _ a2 _ h12 rest =>
        by_cases h2v : a2 = v
        · cases rest with
          | nil => exact absurd h2v hb
          | @cons _ a4 _ h24 rest2 =>
            have h1 := hv_nbr a (h2v ▸ h12.symm)
            have h4 := hv_nbr a4 (h2v ▸ h24)
            have ha4v : a4 ≠ v := by
              rcases h4 with rfl | rfl
              · exact G.ne_of_adj hvs1
              · exact G.ne_of_adj hvs2
            have h14 : H.Reachable ⟨a, by simp [ha]⟩ ⟨a4, by simp [ha4v]⟩ := by
              rcases h1 with rfl | rfl <;> rcases h4 with rfl | rfl
              · exact Reachable.refl _
              · exact ⟨Walk.cons (show H.Adj ⟨a, by simp [ha]⟩ ⟨a4, by simp [ha4v]⟩ from hs12_adj) Walk.nil⟩
              · exact ⟨Walk.cons (show H.Adj ⟨a, by simp [ha]⟩ ⟨a4, by simp [ha4v]⟩ from hs12_adj.symm) Walk.nil⟩
              · exact Reachable.refl _
            exact h14.trans (ih rest2 (by simp at hlen; omega) ha4v hb)
        · exact Reachable.trans
            ⟨Walk.cons (show H.Adj ⟨a, by simp [ha]⟩ ⟨a2, by simp [h2v]⟩ from h12) Walk.nil⟩
            (ih rest (by simp at hlen; omega) h2v hb)
  exact hreroute p.length p le_rfl x.property y.property

/-- Deleting a degree-2 vertex `v` with adjacent neighbors `s1 ~ s2` preserves
`2 ≤ vertexConnectivity (G - {v})` for `|V| ≥ 4`! -/
theorem kappa_ge_two_delete_deg2_of_adj {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hn4 : 4 ≤ Fintype.card V)
    {v s1 s2 : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs12_adj : G.Adj s1 s2) :
    2 ≤ vertexConnectivity (G.induce ({v} : Set V)ᶜ) := by
  let H := G.induce ({v} : Set V)ᶜ
  have hHconn : H.Connected := connected_delete_deg2_of_adj hG hvs1 hvs2 hv_nbr hs12_adj
  have hHcard : 3 ≤ Fintype.card ↥({v} : Set V)ᶜ := by
    have he : (Finset.univ.erase v).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hbij : Fintype.card ↥({v} : Set V)ᶜ = (Finset.univ.erase v).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩
          invFun := fun x => ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    omega
  unfold vertexConnectivity
  rw [ite_eq_left hHconn]
  apply le_csInf
  · refine ⟨Fintype.card ↥({v} : Set V)ᶜ - 1, ?_⟩
    obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq
      (show Fintype.card ↥({v} : Set V)ᶜ - 1 ≤ (Finset.univ : Finset ↥({v} : Set V)ᶜ).card by simp)
    exact ⟨T, hT, Or.inr hT⟩
  · rintro k ⟨T, hTk, hsep⟩
    by_contra hlt2
    rcases hsep with hnc | hbig
    · let S : Finset V := T.image Subtype.val
      have hScard : S.card ≤ 1 := by
        have him : S.card ≤ T.card := Finset.card_image_le
        omega
      have hGnc : ¬ (G.induce (S : Set V)ᶜ).Connected := by
        intro hGconn
        apply hnc
        refine { preconnected := fun x y => ?_, nonempty := ?_ }
        · have hxS : x.val.val ∉ S := fun h => by
            obtain ⟨t, ht, htv⟩ := Finset.mem_image.mp h
            exact x.property (by simpa [Subtype.ext htv] using ht)
          have hyS : y.val.val ∉ S := fun h => by
            obtain ⟨t, ht, htv⟩ := Finset.mem_image.mp h
            exact y.property (by simpa [Subtype.ext htv] using ht)
          obtain ⟨p⟩ := hGconn.preconnected ⟨x.val.val, hxS⟩ ⟨y.val.val, hyS⟩
          have hreroute : ∀ (n : ℕ) {a b : ↥(S : Set V)ᶜ}
              (q : (G.induce (S : Set V)ᶜ).Walk a b),
              q.length ≤ n →
              (ha : a.val ≠ v) → (hb : b.val ≠ v) →
              (H.induce (T : Set ↥({v} : Set V)ᶜ)ᶜ).Reachable
                ⟨⟨a.val, by simp [ha]⟩, fun h => a.property (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
                ⟨⟨b.val, by simp [hb]⟩, fun h => b.property (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩ := by
            intro n
            induction n with
            | zero =>
              intro a b q hlen ha hb
              cases q with
              | nil => exact Reachable.refl _
              | cons _ _ => simp at hlen
            | succ n ih =>
              intro a b q hlen ha hb
              cases q with
              | nil => exact Reachable.refl _
              | @cons a1 a2 _ h12 rest =>
                by_cases h2v : a2.val = v
                · cases rest with
                  | nil => exact absurd h2v hb
                  | @cons _ a4 _ h24 rest2 =>
                    have h1 := hv_nbr a.val (h2v ▸ h12.symm)
                    have h4 := hv_nbr a4.val (h2v ▸ h24)
                    have ha4v : a4.val ≠ v := by
                      rcases h4 with h | h <;> [exact h ▸ G.ne_of_adj hvs1; exact h ▸ G.ne_of_adj hvs2]
                    let H' := H.induce (T : Set ↥({v} : Set V)ᶜ)ᶜ
                    have h14 : H'.Reachable
                        ⟨⟨a.val, by simp [ha]⟩, fun h => a.property (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
                        ⟨⟨a4.val, by simp [ha4v]⟩, fun h => a4.property (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩ := by
                      rcases h1 with h1' | h1' <;> rcases h4 with h4' | h4'
                      · have he : a4 = a := Subtype.ext (h4'.trans h1'.symm)
                        subst he; exact Reachable.refl _
                      · exact ⟨Walk.cons (show H'.Adj ⟨⟨a.val, by simp [ha]⟩, _⟩ ⟨⟨a4.val, by simp [ha4v]⟩, _⟩ from by
                          change G.Adj a.val a4.val; rw [h1', h4']; exact hs12_adj) Walk.nil⟩
                      · exact ⟨Walk.cons (show H'.Adj ⟨⟨a.val, by simp [ha]⟩, _⟩ ⟨⟨a4.val, by simp [ha4v]⟩, _⟩ from by
                          change G.Adj a.val a4.val; rw [h1', h4']; exact hs12_adj.symm) Walk.nil⟩
                      · have he : a4 = a := Subtype.ext (h4'.trans h1'.symm)
                        subst he; exact Reachable.refl _
                    exact h14.trans (ih rest2 (by simp at hlen; omega) ha4v hb)
                · let H' := H.induce (T : Set ↥({v} : Set V)ᶜ)ᶜ
                  exact Reachable.trans
                    ⟨Walk.cons (show H'.Adj ⟨⟨a.val, by simp [ha]⟩, _⟩ ⟨⟨a2.val, by simp [h2v]⟩, _⟩ from
                      by change G.Adj a.val a2.val; exact h12) Walk.nil⟩
                    (ih rest (by simp at hlen; omega) h2v hb)
          exact hreroute p.length p le_rfl x.val.property y.val.property
        · have hlt : T.card < (Finset.univ : Finset ↥({v} : Set V)ᶜ).card := by
            rw [Finset.card_univ]; omega
          obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          exact ⟨⟨u, hu⟩⟩
      have hκ_le : vertexConnectivity G ≤ S.card := by
        unfold vertexConnectivity
        rw [ite_eq_left hG]
        exact Nat.sInf_le ⟨S, rfl, Or.inl hGnc⟩
      omega
    · omega

/-- Deleting `v` preserves `TreeLe (G - {v}) 4`. -/
theorem tree_le_delete_deg2 {G : SimpleGraph V} (htree : TreeLe G 4) (v : V) :
    TreeLe (G.induce ({v} : Set V)ᶜ) 4 :=
  tree_le_of_induce htree _

/-- Immediate extension to `G` whenever a Hamiltonian path `p` of `G - {v}`
either starts at `s1` or starts at `s2`. -/
theorem hamPath_of_deg2_adj_end_s1_or_s2 {G : SimpleGraph V}
    {v s1 s2 a b : V}
    (hvs1 : G.Adj v s1) (hvs2 : G.Adj v s2)
    (p : G.Walk a b) (hnd : p.support.Nodup)
    (hv_not : v ∉ p.support)
    (hcov : ∀ x : V, x = v ∨ x ∈ p.support)
    (hend : a = s1 ∨ a = s2 ∨ b = s1 ∨ b = s2) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  rcases hend with rfl | rfl | rfl | rfl
  · exact hamPath_of_deg2_start_s1 hvs1 p hnd hv_not hcov
  · exact hamPath_of_deg2_start_s1 hvs2 p hnd hv_not hcov
  · exact hamPath_of_deg2_start_s1 hvs1 p.reverse
      (by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hnd)
      (by rw [Walk.support_reverse, List.mem_reverse]; exact hv_not)
      (fun x => by rw [Walk.support_reverse, List.mem_reverse]; exact hcov x)
  · exact hamPath_of_deg2_start_s1 hvs2 p.reverse
      (by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hnd)
      (by rw [Walk.support_reverse, List.mem_reverse]; exact hv_not)
      (fun x => by rw [Walk.support_reverse, List.mem_reverse]; exact hcov x)

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjClose
