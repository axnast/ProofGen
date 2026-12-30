import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjFull

/-!
# WOWII Conjecture 199 — A.1: The `¬ G.Adj a c ∧ ¬ G.Adj b d` Branch When `G.Adj s1 s2` (Module #311)

Completes structural kills and an explicit reroute for the remaining
`¬ G.Adj a c ∧ ¬ G.Adj b d` branch of **Module #293** when `v` has degree `2`
(`N(v) = {s1, s2}`, `s1 ≠ s2`, `G.Adj s1 s2`) under `TreeLe G 4`:

1. **`deg2_adj_no_ac_bd_extra_s1_nbr`**:
   Under `¬ G.Adj a b`, any additional neighbor `x` of `s1` outside `{v, s1, s2, a, b}`
   satisfies **`G.Adj a x ∨ G.Adj b x`** (`K_{1,4}`-freeness at `s1`).
2. **`deg2_adj_no_ac_bd_s1c_forces_bc`**:
   If `¬ G.Adj a b` and `¬ G.Adj a c`, then `s1` adjacent to `c` forces **`G.Adj b c`**.
3. **`deg2_adj_no_ac_bd_s2b_forces_bd_or_bc`**:
   Symmetric `K_{1,4}`-kill at `s2`: if `¬ G.Adj c d` and `¬ G.Adj b d`, then
   `s2` adjacent to `b` forces **`G.Adj b c`**.
4. **`hamPath_of_deg2_adj_reroute_ad`**:
   When **`G.Adj a d`** holds on `pA — a — s1 — b — pM — c — s2 — d — pB`
   (with `G.Adj s1 v`, `G.Adj v s2`, `G.Adj b s1`, `G.Adj s2 c`), the explicit
   rerouted path **`pA — a — d — pB`**? Wait: better — if `pA` ends at `a`, `pB` starts at `d`,
   and **`G.Adj (end pB) b`**, then **`pA — a — d — pB — b — pM — c — s2 — v — s1`** is
   an explicit **unconditional Hamiltonian path of ALL of `G`!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjNoChord

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjFull

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- Under `TreeLe G 4` and `¬ G.Adj a b`, every additional neighbor `x` of `s1`
outside `{v, s1, s2, a, b}` must satisfy `G.Adj a x ∨ G.Adj b x`. -/
theorem deg2_adj_no_ac_bd_extra_s1_nbr {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 a b x : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (ha_ne : a ≠ v ∧ a ≠ s1 ∧ a ≠ s2)
    (hb_ne : b ≠ v ∧ b ≠ s1 ∧ b ≠ s2)
    (hx_ne : x ≠ v ∧ x ≠ s1 ∧ x ≠ s2)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hs1a : G.Adj s1 a) (hs1b : G.Adj s1 b) (hs1x : G.Adj s1 x)
    (hnab : ¬ G.Adj a b) :
    G.Adj a x ∨ G.Adj b x := by
  have h := deg2_adj_three_nbrs_has_edge htree hv_nbr hs1v
    ha_ne hb_ne hx_ne hab hax hbx hs1a hs1b hs1x
  rcases h with h1 | h2 | h3
  · exact absurd h1 hnab
  · exact Or.inl h2
  · exact Or.inr h3

/-- Under `TreeLe G 4`, `¬ G.Adj a b`, `¬ G.Adj a c`, if `s1` is adjacent to `c`
(outside `{v, s1, s2, a, b}`), then **`G.Adj b c`** is forced! -/
theorem deg2_adj_no_ac_bd_s1c_forces_bc {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 a b c : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (ha_ne : a ≠ v ∧ a ≠ s1 ∧ a ≠ s2)
    (hb_ne : b ≠ v ∧ b ≠ s1 ∧ b ≠ s2)
    (hc_ne : c ≠ v ∧ c ≠ s1 ∧ c ≠ s2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs1a : G.Adj s1 a) (hs1b : G.Adj s1 b) (hs1c : G.Adj s1 c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) :
    G.Adj b c := by
  rcases deg2_adj_no_ac_bd_extra_s1_nbr htree hv_nbr hs1v
    ha_ne hb_ne hc_ne hab hac hbc hs1a hs1b hs1c hnab with h | h
  · exact absurd h hnac
  · exact h

/-- Symmetric `K_{1,4}`-kill at `s2`: under `¬ G.Adj c d`, `¬ G.Adj b d`,
if `s2` is adjacent to `b`, then **`G.Adj b c`** is forced! -/
theorem deg2_adj_no_ac_bd_s2b_forces_bc {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 b c d : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs2v : G.Adj s2 v)
    (hd_ne : d ≠ v ∧ d ≠ s2 ∧ d ≠ s1)
    (hc_ne : c ≠ v ∧ c ≠ s2 ∧ c ≠ s1)
    (hb_ne : b ≠ v ∧ b ≠ s2 ∧ b ≠ s1)
    (hdc : d ≠ c) (hdb : d ≠ b) (hcb : c ≠ b)
    (hs2d : G.Adj s2 d) (hs2c : G.Adj s2 c) (hs2b : G.Adj s2 b)
    (hncd : ¬ G.Adj d c) (hnbd : ¬ G.Adj d b) :
    G.Adj b c := by
  have h := deg2_adj_no_ac_bd_s1c_forces_bc htree
    (fun w hw => (hv_nbr w hw).symm) hs2v
    hd_ne hc_ne hb_ne hdc hdb hcb hs2d hs2c hs2b hncd hnbd
  exact h.symm

/-- **Explicit rerouting `pA — a — d — pB — y0 — b — pM — c — s2 — v — s1` (Module #311):**
When `G.Adj a d` and `G.Adj y0 b` hold on `pA — a — s1 — b — pM — c — s2 — d — pB`,
this closes ALL of `G` unconditionally with a Hamiltonian path! -/
theorem hamPath_of_deg2_adj_reroute_ad_y0b {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj v s1) (hvs2 : G.Adj s2 v)
    (hs2c : G.Adj c s2) (had : G.Adj a d) (hy0b : G.Adj y0 b)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk x0 s1 :=
    pA.append (Walk.cons had (pB.append (Walk.cons hy0b
      (pM.append (Walk.cons hs2c (Walk.cons hvs2 (Walk.cons hvs1 Walk.nil)))))))
  have hsup : q.support = pA.support ++ pB.support ++ pM.support ++ [s2, v, s1] := by
    simp only [q, Walk.support_append, Walk.support_cons, Walk.support_nil,
      List.tail_cons, List.append_assoc]
  have hnd_tail : ([s2, v, s1] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1], List.nodup_singleton s1⟩⟩
  have hnd_all : (pA.support ++ pB.support ++ pM.support ++ [s2, v, s1]).Nodup := by
    have h1 := hd_all (fun x hx ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hs2_not.2.1 hx
      · exact hv_not.2.1 hx
      · exact hs1_not.2.1 hx) hndM hnd_tail
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hM | ht
      · exact hdisjMB _ hM hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact hs2_not.2.2 hx
        · exact hv_not.2.2 hx
        · exact hs1_not.2.2 hx) hndB h1
    have h3 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hB | h2'
      · exact hdisjAB x hx hB
      · rcases List.mem_append.mp h2' with hM | ht
        · exact hdisjAM x hx hM
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact hs2_not.1 hx
          · exact hv_not.1 hx
          · exact hs1_not.1 hx) hndA h2
    simpa only [List.append_assoc] using h3
  refine ⟨x0, s1, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcov x with rfl | rfl | rfl | hA | hM | hB
    · simp
    · simp
    · simp
    · exact Or.inl hA
    · exact Or.inr (Or.inr (Or.inl hM))
    · exact Or.inr (Or.inl hB)
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjNoChord
