import ProofGen.Conjecture199.Conjecture199L1Base

open SimpleGraph

namespace ProofGen.Conjecture199.L1

variable {α : Type*} [Fintype α] [DecidableEq α]

section Blue

variable {G : SimpleGraph α} {x : α}

/-- A blue edge (w.r.t. the completion at `x`) is an edge of the completion that is
not an edge of `G`. -/
def Blue (G : SimpleGraph α) (x : α) (u v : α) : Prop :=
  (localCompletion G x).Adj u v ∧ ¬ G.Adj u v

lemma blue_iff {G : SimpleGraph α} {x u v : α} (h : u ≠ v) :
    Blue G x u v ↔ ¬ G.Adj u v ∧ G.Adj x u ∧ G.Adj x v := by
  rw [Blue, adj_localCompletion h]
  tauto

lemma Blue.adj_completion {u v : α} (h : Blue G x u v) : (localCompletion G x).Adj u v :=
  h.1

lemma Blue.not_adj {u v : α} (h : Blue G x u v) : ¬ G.Adj u v :=
  h.2

lemma Blue.ne {u v : α} (h : Blue G x u v) : u ≠ v := by
  intro h'
  subst h'
  exact (localCompletion G x).loopless.irrefl u h.1

lemma Blue.symm {u v : α} (h : Blue G x u v) : Blue G x v u :=
  ⟨h.1.symm, fun h' => h.2 h'.symm⟩

lemma Blue.left_mem {u v : α} (h : Blue G x u v) : u ∈ G.neighborSet x := by
  rcases (adj_localCompletion h.ne).mp h.1 with h' | ⟨hxu, hxv⟩
  · exact absurd h' h.2
  · exact hxu

lemma Blue.right_mem {u v : α} (h : Blue G x u v) : v ∈ G.neighborSet x :=
  h.symm.left_mem

end Blue

/-- In the local completion, two distinct neighbours of `x` are adjacent. -/
lemma adj_localCompletion_of_neighbor {G : SimpleGraph α} {x u v : α} (h : u ≠ v)
    (hu : G.Adj x u) (hv : G.Adj x v) : (localCompletion G x).Adj u v :=
  (adj_localCompletion h).mpr (Or.inr ⟨hu, hv⟩)

/-- Local completion preserves claw-freeness (Ryjáček 1997, Prop. 2(i)). -/
theorem clawFree_localCompletion {G : SimpleGraph α} {x : α} (hc : ClawFree G) :
    ClawFree (localCompletion G x) := by
  intro z y1 y2 y3 h1 h2 h3 hne12 hne13 hne23
  by_contra hcon
  push_neg at hcon
  obtain ⟨hnab, hnac, hnbc⟩ := hcon
  have new_of_not : ∀ {u : α}, ¬ G.Adj z u → (localCompletion G x).Adj z u →
      G.Adj x z ∧ G.Adj x u := by
    intro u hnu hzu
    rcases (adj_localCompletion hzu.ne).mp hzu with h | h
    · exact absurd h hnu
    · exact h
  have key : ∀ {u w t : α}, (localCompletion G x).Adj z u →
      (localCompletion G x).Adj z w → (localCompletion G x).Adj z t → ¬ G.Adj z u →
      ¬ (localCompletion G x).Adj u w → ¬ (localCompletion G x).Adj u t →
      ¬ (localCompletion G x).Adj w t → u ≠ w → u ≠ t → w ≠ t → False := by
    intro u w t hzu hzw hzt hnu hnuw hnut hnwt huw hut hwt
    have hxz : G.Adj x z := (new_of_not hnu hzu).1
    have hxu : G.Adj x u := (new_of_not hnu hzu).2
    have hw : G.Adj z w := by
      by_contra hnw
      have hxw : G.Adj x w := (new_of_not hnw hzw).2
      exact hnuw ((adj_localCompletion huw).mpr (Or.inr ⟨hxu, hxw⟩))
    have ht : G.Adj z t := by
      by_contra hnt
      have hxt : G.Adj x t := (new_of_not hnt hzt).2
      exact hnut ((adj_localCompletion hut).mpr (Or.inr ⟨hxu, hxt⟩))
    have hxw : ¬ G.Adj x w :=
      fun h' => hnuw ((adj_localCompletion huw).mpr (Or.inr ⟨hxu, h'⟩))
    have hxt : ¬ G.Adj x t :=
      fun h' => hnut ((adj_localCompletion hut).mpr (Or.inr ⟨hxu, h'⟩))
    have hxw' : x ≠ w := by
      rintro rfl
      exact hnuw ((adj_localCompletion huw).mpr (Or.inl hxu.symm))
    have hxt' : x ≠ t := by
      rintro rfl
      exact hnut ((adj_localCompletion hut).mpr (Or.inl hxu.symm))
    rcases hc z hxz.symm hw ht hxw' hxt' hwt with h' | h' | h'
    · exact hxw h'
    · exact hxt h'
    · exact hnwt (le_localCompletion _ _ h')
  by_cases ho1 : G.Adj z y1
  · by_cases ho2 : G.Adj z y2
    · by_cases ho3 : G.Adj z y3
      · rcases hc z ho1 ho2 ho3 hne12 hne13 hne23 with h | h | h
        · exact hnab (le_localCompletion _ _ h)
        · exact hnac (le_localCompletion _ _ h)
        · exact hnbc (le_localCompletion _ _ h)
      · exact key h3 h1 h2 ho3 (fun h' => hnac h'.symm) (fun h' => hnbc h'.symm)
          hnab hne13.symm hne23.symm hne12
    · by_cases ho3 : G.Adj z y3
      · exact key h2 h1 h3 ho2 (fun h' => hnab h'.symm) hnbc hnac
          hne12.symm hne23 hne13
      · exact hnbc (adj_localCompletion_of_neighbor hne23
          (new_of_not ho2 h2).2 (new_of_not ho3 h3).2)
  · by_cases ho2 : G.Adj z y2
    · by_cases ho3 : G.Adj z y3
      · exact key h1 h2 h3 ho1 hnab hnac hnbc hne12 hne13 hne23
      · exact hnac (adj_localCompletion_of_neighbor hne13
          (new_of_not ho1 h1).2 (new_of_not ho3 h3).2)
    · by_cases ho3 : G.Adj z y3
      · exact hnab (adj_localCompletion_of_neighbor hne12
          (new_of_not ho1 h1).2 (new_of_not ho2 h2).2)
      · exact hnab (adj_localCompletion_of_neighbor hne12
          (new_of_not ho1 h1).2 (new_of_not ho2 h2).2)

end ProofGen.Conjecture199.L1
