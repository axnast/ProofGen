import ProofGen.Conjecture199.Conjecture199BJCompLemma12

/-!
# WOWII Conjecture 199 - Bigalke-Jung Lemma 12 core, detour disjointness (Module #78)

Stage A: the detour disjointness needed in the proof of Lemma 12.  Two arcs
from `u_1 = cyc (cSucc a)` to consecutive cycle vertices `x` and `x^+` have no
common interior vertex: otherwise, choosing a shared vertex `z` minimising the
sum of its support indices in the two arcs, the subarcs `x → z` (along the first
arc reversed) and `z → x^+` (along the second arc) together with the long cycle
segment `C[x^+, x]` form a cycle longer than `C`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma12Detour

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma12
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma14
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two arcs from `u_1` to consecutive cycle vertices `x, x^+` meet only at
`u_1`. -/
theorem arc_support_inter {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    {a x : Fin L}
    (Bx : Arc G cyc H (cyc (cSucc a)) (cyc x))
    (Bx' : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc x))) :
    ∀ z : V, z ∈ Bx.p.support → z ∈ Bx'.p.support → z = cyc (cSucc a) := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  intro z hzB hzB'
  by_contra hz_ne_u
  -- the minimal shared vertex
  set S : Finset V := (Bx.p.support.toFinset ∩ Bx'.p.support.toFinset).erase
    (cyc (cSucc a)) with hSdef
  have hz0S : z ∈ S := by
    simp only [hSdef, Finset.mem_erase, Finset.mem_inter, List.mem_toFinset]
    exact ⟨hz_ne_u, hzB, hzB'⟩
  have hS_nonempty : S.Nonempty := ⟨z, hz0S⟩
  obtain ⟨z, hzS, hzmax⟩ := Finset.exists_max_image S
    (fun w => Bx.p.support.idxOf w) hS_nonempty
  have hzBx : z ∈ Bx.p.support := by
    have h := hzS
    simp only [hSdef, Finset.mem_erase, Finset.mem_inter, List.mem_toFinset] at h
    exact h.2.1
  have hzBx' : z ∈ Bx'.p.support := by
    have h := hzS
    simp only [hSdef, Finset.mem_erase, Finset.mem_inter, List.mem_toFinset] at h
    exact h.2.2
  have hz_ne_u : z ≠ cyc (cSucc a) := by
    have h := hzS
    simp only [hSdef, Finset.mem_erase, Finset.mem_inter, List.mem_toFinset] at h
    exact h.1
  have hz_ne_x : z ≠ cyc x := by
    rcases Bx'.mem_support hzBx' with h | h | h
    · exact absurd h hz_ne_u
    · intro hz_eq
      have : cyc (cSucc x) = cyc x := h.symm.trans hz_eq
      exact cSucc_ne_self hL x (hcyc this)
    · intro hz_eq
      exact h.1 ⟨x, hz_eq.symm⟩
  have hz_ne_x' : z ≠ cyc (cSucc x) := by
    rcases Bx.mem_support hzBx with h | h | h
    · exact absurd h hz_ne_u
    · intro hz_eq
      have : cyc x = cyc (cSucc x) := h.symm.trans hz_eq
      exact cSucc_ne_self hL x (hcyc this).symm
    · intro hz_eq
      exact h.1 ⟨cSucc x, hz_eq.symm⟩
  -- index facts
  have hidxBx_pos : 0 < Bx.p.support.idxOf z := by
    by_contra hnot
    push_neg at hnot
    have h0 : Bx.p.support.idxOf z = 0 := by omega
    have hget := List.getElem_idxOf (xs := Bx.p.support) (x := z)
      (List.idxOf_lt_length_iff.mpr hzBx)
    have hhead : Bx.p.support[0]'(by
        have h1 : 0 < Bx.p.support.length := by
          rw [Walk.length_support]
          exact Nat.succ_pos _
        exact h1) = cyc (cSucc a) := by
      have h2 := Walk.getVert_eq_support_getElem Bx.p (Nat.zero_le _)
      simpa using h2.symm
    have heq0 : Bx.p.support[0]'(by
        have h1 : 0 < Bx.p.support.length := by
          rw [Walk.length_support]
          exact Nat.succ_pos _
        exact h1) =
        Bx.p.support[Bx.p.support.idxOf z]'(List.idxOf_lt_length_iff.mpr hzBx) := by
      simp only [h0]
    exact hz_ne_u (hget.symm.trans (heq0.symm.trans hhead))
  have hidxBx'_pos : 0 < Bx'.p.support.idxOf z := by
    by_contra hnot
    push_neg at hnot
    have h0 : Bx'.p.support.idxOf z = 0 := by omega
    have hget := List.getElem_idxOf (xs := Bx'.p.support) (x := z)
      (List.idxOf_lt_length_iff.mpr hzBx')
    have hhead : Bx'.p.support[0]'(by
        have h1 : 0 < Bx'.p.support.length := by
          rw [Walk.length_support]
          exact Nat.succ_pos _
        exact h1) = cyc (cSucc a) := by
      have h2 := Walk.getVert_eq_support_getElem Bx'.p (Nat.zero_le _)
      simpa using h2.symm
    have heq0 : Bx'.p.support[0]'(by
        have h1 : 0 < Bx'.p.support.length := by
          rw [Walk.length_support]
          exact Nat.succ_pos _
        exact h1) =
        Bx'.p.support[Bx'.p.support.idxOf z]'(List.idxOf_lt_length_iff.mpr hzBx') := by
      simp only [h0]
    exact hz_ne_u (hget.symm.trans (heq0.symm.trans hhead))
  -- the two subarcs through `z`
  set A : G.Walk (cyc x) z := (Bx.p.dropUntil z hzBx).reverse with hAdef
  set B' : G.Walk z (cyc (cSucc x)) := Bx'.p.dropUntil z hzBx' with hB'def
  have hA_path : A.IsPath := (Bx.isPath.dropUntil hzBx).reverse
  have hB'_path : B'.IsPath := Bx'.isPath.dropUntil hzBx'
  have hAlen : 1 ≤ A.length := by
    rw [hAdef, Walk.length_reverse]
    by_contra hlt
    push_neg at hlt
    have h0 : (Bx.p.dropUntil z hzBx).length = 0 := by omega
    exact hz_ne_x (Walk.eq_of_length_eq_zero h0)
  have hB'len : 1 ≤ B'.length := by
    rw [hB'def]
    by_contra hlt
    push_neg at hlt
    have h0 : (Bx'.p.dropUntil z hzBx').length = 0 := by omega
    exact hz_ne_x' (Walk.eq_of_length_eq_zero h0)
  -- support/index characterisations of the dropUntil segments
  have hAsupp : ∀ {w : V}, w ∈ A.support →
      w ∈ Bx.p.support ∧ Bx.p.support.idxOf z ≤ Bx.p.support.idxOf w := by
    intro w hw
    have hw2 : w ∈ (Bx.p.dropUntil z hzBx).support := by
      have h := hw
      rw [hAdef, Walk.support_reverse, List.mem_reverse] at h
      exact h
    rw [support_dropUntil_eq_drop] at hw2
    have hmem : w ∈ Bx.p.support := List.mem_of_mem_drop hw2
    refine ⟨hmem, ?_⟩
    have hnd := Bx.isPath.support_nodup
    exact (mem_drop_iff_idxOf_ge (l := Bx.p.support) (a := w) hnd hmem).mp hw2
  have hB'supp : ∀ {w : V}, w ∈ B'.support →
      w ∈ Bx'.p.support ∧ Bx'.p.support.idxOf z ≤ Bx'.p.support.idxOf w := by
    intro w hw
    have hw2 : w ∈ (Bx'.p.dropUntil z hzBx').support := by
      simpa [hB'def] using hw
    rw [support_dropUntil_eq_drop] at hw2
    have hmem : w ∈ Bx'.p.support := List.mem_of_mem_drop hw2
    refine ⟨hmem, ?_⟩
    have hnd := Bx'.isPath.support_nodup
    exact (mem_drop_iff_idxOf_ge (l := Bx'.p.support) (a := w) hnd hmem).mp hw2
  -- `u_1` is at index 0 in both arc supports
  have hidx_u_Bx : Bx.p.support.idxOf (cyc (cSucc a)) = 0 := by
    have hget := List.getElem_idxOf (xs := Bx.p.support) (x := cyc (cSucc a))
      (List.idxOf_lt_length_iff.mpr (Walk.start_mem_support Bx.p))
    have hhead : Bx.p.support[0]'(by
        rw [Walk.length_support]
        exact Nat.succ_pos _) = cyc (cSucc a) := by
      have h2 := Walk.getVert_eq_support_getElem Bx.p (Nat.zero_le _)
      simpa using h2.symm
    exact (List.Nodup.getElem_inj_iff Bx.isPath.support_nodup).mp
      (hget.trans hhead.symm)
  have hidx_u_Bx' : Bx'.p.support.idxOf (cyc (cSucc a)) = 0 := by
    have hget := List.getElem_idxOf (xs := Bx'.p.support) (x := cyc (cSucc a))
      (List.idxOf_lt_length_iff.mpr (Walk.start_mem_support Bx'.p))
    have hhead : Bx'.p.support[0]'(by
        rw [Walk.length_support]
        exact Nat.succ_pos _) = cyc (cSucc a) := by
      have h2 := Walk.getVert_eq_support_getElem Bx'.p (Nat.zero_le _)
      simpa using h2.symm
    exact (List.Nodup.getElem_inj_iff Bx'.isPath.support_nodup).mp
      (hget.trans hhead.symm)
  -- the concatenated arc `x → x^+` through `z` is a path
  have hdisjAB : A.support.tail.Disjoint B'.support.tail := by
    rw [List.disjoint_left]
    intro w hwA hwB'
    have hwS : w ∈ S := by
      simp only [hSdef, Finset.mem_erase, Finset.mem_inter, List.mem_toFinset]
      have h1 := (hAsupp (List.mem_of_mem_tail hwA)).1
      have h2 := (hB'supp (List.mem_of_mem_tail hwB')).1
      refine ⟨?_, h1, h2⟩
      intro hw_eq
      subst hw_eq
      have hidx := (hAsupp (List.mem_of_mem_tail hwA)).2
      omega
    have hle2 : Bx.p.support.idxOf w ≤ Bx.p.support.idxOf z := hzmax w hwS
    have hge1 := (hAsupp (List.mem_of_mem_tail hwA)).2
    have hw_eq_z : w = z := by
      by_cases hidx_eq : Bx.p.support.idxOf w = Bx.p.support.idxOf z
      · have hget1 := List.getElem_idxOf (xs := Bx.p.support) (x := w)
          (List.idxOf_lt_length_iff.mpr (hAsupp (List.mem_of_mem_tail hwA)).1)
        have hget2 := List.getElem_idxOf (xs := Bx.p.support) (x := z)
          (List.idxOf_lt_length_iff.mpr hzBx)
        have heq1 : Bx.p.support[Bx.p.support.idxOf w]'(by
            exact List.idxOf_lt_length_iff.mpr (hAsupp (List.mem_of_mem_tail hwA)).1) =
            Bx.p.support[Bx.p.support.idxOf z]'(List.idxOf_lt_length_iff.mpr hzBx) := by
          simp only [hidx_eq]
        exact hget1.symm.trans (heq1.trans hget2)
      · exfalso
        omega
    subst hw_eq_z
    exact start_not_mem_tail hB'_path hwB'
  -- the concatenated arc `x → x^+` through `z` is a path
  have hstart : cyc x ∉ B'.support.tail := by
    intro hmem
    have hsupp := hB'supp (List.mem_of_mem_tail hmem)
    rcases Bx'.mem_support hsupp.1 with h | h | h
    · rw [h] at hsupp
      omega
    · have : cyc x = cyc (cSucc x) := h
      exact cSucc_ne_self hL x (hcyc this).symm
    · exact h.1 ⟨x, rfl⟩
  have hAB_path : (A.append B').IsPath :=
    isPath_append_of_tail_disjoint hA_path hB'_path hstart hdisjAB
  -- close with the long cycle segment
  have hseg_path : (cycSegWalk hc (cSucc x) x).IsPath := cycSegWalk_isPath hc _ _
  have hdisj2 : (A.append B').support.tail.Disjoint
      (cycSegWalk hc (cSucc x) x).support.tail := by
    rw [List.disjoint_left]
    intro w hwP hwseg
    have hwsegC : Cmem cyc w :=
      cycSegWalk_tail_mem_Cmem hc _ _ hwseg
    have hwPsupp : w ∈ (A.append B').support := List.mem_of_mem_tail hwP
    rw [Walk.support_append, List.mem_append] at hwPsupp
    rcases hwPsupp with hwA | hwB'
    · have hsupp := hAsupp hwA
      rcases Bx.mem_support hsupp.1 with h | h | h
      · rw [h] at hsupp
        omega
      · subst h
        exact start_not_mem_tail hAB_path hwP
      · exact h.1 hwsegC
    · have hsupp := hB'supp (List.mem_of_mem_tail hwB')
      rcases Bx'.mem_support hsupp.1 with h | h | h
      · rw [h] at hsupp
        omega
      · subst h
        exact start_not_mem_tail hseg_path hwseg
      · exact h.1 hwsegC
  have hCycle : ((A.append B').append (cycSegWalk hc (cSucc x) x)).IsCycle :=
    hAB_path.isCycle_append hseg_path hdisj2 (Or.inl (by
      rw [Walk.length_append]
      omega))
  have hseg_len : (cycSegWalk hc (cSucc x) x).length = L - 1 := by
    rw [cycSegWalk_length]
    have e1 : pos x (cSucc x) = 1 := pos_cSucc_self hL x
    have e2 : pos x x = 0 := pos_self x
    have h := fdist_eq_wrap_of_pos_gt x (cSucc x) x (by omega)
    omega
  exact false_of_cycleWalk_gt hmax hCycle (by
    rw [Walk.length_append, Walk.length_append, hseg_len]
    omega)

end ProofGen.Conjecture199.BJCompLemma12Detour
