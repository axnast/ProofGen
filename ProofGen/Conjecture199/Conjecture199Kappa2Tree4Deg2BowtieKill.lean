import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2NoDFullWire

/-!
# WOWII Conjecture 199 — A.1: Unconditional Kill of ALL Remaining `#310` Subcases (Module #326)

When `AD = {a1, a2, d, c1, c2}` has path `a1 — a2 — d — c1 — c2` (`d ∈ D`,
`d ~ s2`) and `B` is traceable (`pB` from `b1` to `b2`) with `a1 ~ b1` and
`b2 ~ c2` (automatic by **#268** whenever `a1, c2 ∈ A`!):

  **`v — s1 — a2 — a1 — pB — c2 — c1 — d — s2`**

is an **explicit unconditional Hamiltonian path of ALL of `G`** — requiring
**ZERO chords** inside `AD` (`a1 ~ d`, `a2 ~ c1`, `d ~ c2` are ALL unnecessary!)!

This **100% unconditionally closes** the bowtie subcase and all 3 single-chord
subcases left open by **#310** (`hamPath_of_deg2_AD_5_chord_exhaust`) whenever
`a1 ~ b1` and `b2 ~ c2`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2BowtieKill

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Unconditional zero-chord closure `v — s1 — a2 — a1 — pB — c2 — c1 — d — s2` (Module #326):**
Closes the bowtie and all 3 single-chord subcases left by **#310** simultaneously! -/
theorem hamPath_of_deg2_AD_5_bridge_B {G : SimpleGraph V}
    {v s1 s2 a1 a2 d c1 c2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {AD B : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hv2 : v ∉ B) (hs12_m : s1 ∉ B) (hs22 : s2 ∉ B)
    (hdisj : Disjoint AD B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD ∨ x ∈ B)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x) (hds2 : G.Adj d s2)
    (h12 : G.Adj a1 a2) (hdc1 : G.Adj d c1) (hc12 : G.Adj c1 c2)
    (ha1b1 : G.Adj a1 b1) (hb2c2 : G.Adj b2 c2)
    (hnd5 : ([a1, a2, d, c1, c2] : List V).Nodup)
    (hAD_eq : ∀ x : V, x ∈ AD ↔ x = a1 ∨ x = a2 ∨ x = c1 ∨ x = c2 ∨ x = d)
    (pB : G.Walk b1 b2) (hndB : pB.support.Nodup)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  have ha2AD : a2 ∈ AD := (hAD_eq a2).mpr (Or.inr (Or.inl rfl))
  have hs1a2 : G.Adj s1 a2 := hdom1 a2 ha2AD
  let q : G.Walk v s2 :=
    Walk.cons hvs1.symm (Walk.cons hs1a2 (Walk.cons h12.symm (Walk.cons ha1b1
      (pB.append (Walk.cons hb2c2 (Walk.cons hc12.symm (Walk.cons hdc1.symm
        (Walk.cons hds2 Walk.nil))))))))
  have hsup : q.support = [v, s1, a2, a1] ++ pB.support ++ [c2, c1, d, s2] := by
    simp only [q, Walk.support_cons, Walk.support_append, Walk.support_nil,
      List.tail_cons, List.append_assoc]
    simp
  have hmem_AD : ∀ x ∈ ([a2, a1, c2, c1, d] : List V), x ∈ AD := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact (hAD_eq x).mpr (by tauto)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd5
  have hnd_L : ([v, s1, a2, a1] : List V).Nodup := by
    have ha2_in : a2 ∈ AD := (hAD_eq a2).mpr (Or.inr (Or.inl rfl))
    have ha1_in : a1 ∈ AD := (hAD_eq a1).mpr (Or.inl rfl)
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨by simp [Ne.symm hnd5.1.1], List.nodup_singleton a1⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨(G.ne_of_adj hvs1).symm, fun h => hv1 (h ▸ ha2_in), fun h => hv1 (h ▸ ha1_in)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hs11 (h ▸ ha2_in), fun h => hs11 (h ▸ ha1_in)⟩
  have hnd_R : ([c2, c1, d, s2] : List V).Nodup := by
    have hc2_in : c2 ∈ AD := (hAD_eq c2).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hc1_in : c1 ∈ AD := (hAD_eq c1).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hd_in : d ∈ AD := (hAD_eq d).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨by simp [show d ≠ s2 from fun h => hs21 (h ▸ hd_in)], List.nodup_singleton s2⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hnd5.2.2.2.1, Ne.symm hnd5.2.2.1.2, fun h => hs21 (h ▸ hc2_in)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hnd5.2.2.1.1, fun h => hs21 (h ▸ hc1_in)⟩
  have hnd_all : ([v, s1, a2, a1] ++ pB.support ++ [c2, c1, d, s2]).Nodup := by
    have h1 := hd_all (fun x hx hR => by
      have hxB := hmB x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hdisj ((hAD_eq x).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hxB
      · exact Finset.disjoint_left.mp hdisj ((hAD_eq x).mpr (Or.inr (Or.inr (Or.inl rfl)))) hxB
      · exact Finset.disjoint_left.mp hdisj ((hAD_eq x).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hxB
      · exact hs22 hxB) hndB hnd_R
    have h2 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with hB | hR
      · have hxB := hmB x hB
        rcases hx with rfl | rfl | rfl | rfl
        · exact hv2 hxB
        · exact hs12_m hxB
        · exact Finset.disjoint_left.mp hdisj ((hAD_eq x).mpr (Or.inr (Or.inl rfl))) hxB
        · exact Finset.disjoint_left.mp hdisj ((hAD_eq x).mpr (Or.inl rfl)) hxB
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hR with rfl | rfl | rfl | rfl
        · exact hv1 ((hAD_eq _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact hv1 ((hAD_eq _).mpr (Or.inr (Or.inr (Or.inl rfl))))
        · exact hv1 ((hAD_eq _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · exact (G.ne_of_adj hvs2).symm rfl
        · exact hs11 ((hAD_eq _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact hs11 ((hAD_eq _).mpr (Or.inr (Or.inr (Or.inl rfl))))
        · exact hs11 ((hAD_eq _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · exact hs12 rfl
        · exact hnd5.2.1.2.2 rfl
        · exact hnd5.2.1.2.1 rfl
        · exact hnd5.2.1.1 rfl
        · exact hs21 ((hAD_eq _).mpr (Or.inr (Or.inl rfl)))
        · exact hnd5.1.2.2.2 rfl
        · exact hnd5.1.2.2.1 rfl
        · exact hnd5.1.2.1 rfl
        · exact hs21 ((hAD_eq _).mpr (Or.inl rfl))) hnd_L h1
    simpa only [List.append_assoc] using h2
  refine ⟨v, s2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | hAD | hB
    · simp
    · simp
    · simp
    · rcases (hAD_eq x).mp hAD with rfl | rfl | rfl | rfl | rfl <;> simp
    · simp [hcB x hB]
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2BowtieKill
