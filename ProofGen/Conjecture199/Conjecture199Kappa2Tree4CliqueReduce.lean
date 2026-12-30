import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompSplice

/-!
# WOWII Conjecture 199 — A.1: Clique-Component Contraction to `|C1| = 1` (Module #270)

In ANY `2`-cut `{s1, s2}` where `C1` is a nonempty **clique** universally adjacent
to BOTH `s1` and `s2`, and `C2` is a disjoint remainder (`V = C1 ∪ C2 ∪ {s1, s2}`):

Pick ANY `v ∈ C1` and let `H := G[C2 ∪ {s1, s2, v}]` (an induced subgraph of `G`,
so `TreeLe G 4 → TreeLe H 4` automatically, and `|V(H)| = |V(G)| - |C1| + 1 < |V(G)|`
whenever **`2 ≤ C1.card`**!).

1. **`hamPath_expand_deg2_vertex_to_clique`**:
   Given **ANY** Hamiltonian path `p` of `H = G[C2 ∪ {s1, s2, v}]`, replacing the
   single vertex `v` (whose ONLY neighbors in `H` are `s1` and `s2`) with a
   Hamiltonian path of the clique `C1` produces an **explicit Hamiltonian path of
   ALL of `G`**! (Handles all 3 cases: `v` at start, `v` at end, or `v` internal!)
2. **`tree_le_of_induce`**:
   `TreeLe G k → TreeLe (G.induce S) k` (induced subgraphs inherit `TreeLe`).

Combined with **Module #267**, in any vertex-minimal counterexample to A.1, EVERY
same-side `2`-cut has **`|C1| = 1`** (a single degree-2 vertex `v` with `N(v) = {s1, s2}`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4CliqueReduce

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma list_clique_walk {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (_hnd : L.Nodup)
      (_hclique : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b),
    ∃ (p : G.Walk (L.head hL) (L.getLast hL)), p.support = L
  | [], hL, _, _ => absurd rfl hL
  | [_], _, _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: rest, _, hnd, hclique => by
    obtain ⟨p', hp'⟩ := list_clique_walk (b :: rest) (by simp) hnd.tail
      (fun x hx y hy hxy => hclique x (by simp [hx]) y (by simp [hy]) hxy)
    have hne : a ≠ b := fun he => (List.nodup_cons.mp hnd).1 (he ▸ by simp)
    exact ⟨Walk.cons (hclique a (by simp) b (by simp) hne) p', by
      change a :: p'.support = a :: b :: rest; rw [hp']⟩

/-- Induced subgraphs inherit `TreeLe G k`. -/
theorem tree_le_of_induce {G : SimpleGraph V} {k : ℕ} (htree : TreeLe G k)
    (S : Set V) : TreeLe (G.induce S) k := by
  intro T hT
  let T' : Finset V := T.image Subtype.val
  have hcard : T'.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
  let e : (G.induce S).induce (T : Set S) ≃g G.induce (T' : Set V) :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩)⟩
      invFun := fun y =>
        let h := Finset.mem_image.mp (Finset.mem_coe.mp y.property)
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext
        have h := Finset.mem_image.mp (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩) : x.val.val ∈ (T' : Set V))
        exact h.choose_spec.2
      right_inv := fun y => by
        apply Subtype.ext
        exact (Finset.mem_image.mp (Finset.mem_coe.mp y.property)).choose_spec.2
      map_rel_iff' := by
        intro a b; rfl }
  have hT'_tree : (G.induce (T' : Set V)).IsTree :=
    ⟨e.connected_iff.mp hT.1, by
      intro w cw hcw
      have := hT.2 (cw.map e.symm.toHom) (hcw.map e.symm.injective)
      exact this⟩
  rw [← hcard]
  exact htree T' hT'_tree

/-- **Expanding a degree-2 vertex `v` in a Hamiltonian path of `G[C2 ∪ {s1, s2, v}]`
into a full clique `C1` universally adjacent to both `s1` and `s2` (Module #270).** -/
theorem hamPath_expand_deg2_vertex_to_clique {G : SimpleGraph V}
    {s1 s2 v : V} (hs12 : s1 ≠ s2)
    {C1 C2 : Finset V} (hv : v ∈ C1)
    (hs1C1 : s1 ∉ C1) (hs2C1 : s2 ∉ C1)
    (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (h12 : Disjoint C1 C2)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x)
    (hdom2 : ∀ x ∈ C1, G.Adj s2 x)
    (hcl1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → G.Adj a b)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ C2)
    {a b : ↥(((insert v (insert s1 (insert s2 C2))) : Finset V) : Set V)}
    (p : (G.induce (((insert v (insert s1 (insert s2 C2))) : Finset V) : Set V)).Walk a b)
    (hp_ham : p.IsHamiltonian) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  classical
  let Hset : Finset V := insert v (insert s1 (insert s2 C2))
  have hv_in : v ∈ Hset := Finset.mem_insert_self _ _
  let vs : (Hset : Set V) := ⟨v, hv_in⟩
  have hvs_mem : vs ∈ p.support := hp_ham.mem_support vs
  let L1 : List V := C1.toList
  have hL1_ne : L1 ≠ [] := by simp [L1, Finset.Nonempty.ne_empty ⟨v, hv⟩]
  have hL1_nd : L1.Nodup := Finset.nodup_toList C1
  obtain ⟨p1, hp1⟩ := list_clique_walk L1 hL1_ne hL1_nd
    (fun x hx y hy hxy => hcl1 x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
  have hv_nbr : ∀ w : (Hset : Set V), G.Adj v w.val → w.val = s1 ∨ w.val = s2 := fun w ha =>
    hclosed1 v hv w.val (fun hw1 => by
      have hwH : w.val ∈ Hset := Finset.mem_coe.mp w.property
      simp only [Hset, Finset.mem_insert] at hwH
      rcases hwH with h | h | h | h
      · exact G.ne_of_adj ha h.symm
      · exact hs1C1 (h ▸ hw1)
      · exact hs2C1 (h ▸ hw1)
      · exact Finset.disjoint_left.mp h12 hw1 h) ha
  have hdom_either : ∀ (u : V), (u = s1 ∨ u = s2) → ∀ x ∈ C1, G.Adj u x := fun u hu x hx =>
    hu.elim (fun h => h ▸ hdom1 x hx) (fun h => h ▸ hdom2 x hx)
  let p_map : G.Walk a.val b.val := p.map (Embedding.induce (Hset : Set V)).toHom
  have hlen_p : p.length + 1 = Hset.card := by
    have h := hp_ham.length_eq
    have hc : Fintype.card ↥(Hset : Set V) = Hset.card := Fintype.card_coe Hset
    have hH_pos : 1 ≤ Hset.card := Finset.card_pos.mpr ⟨v, hv_in⟩
    change p.length = Fintype.card ↥(Hset : Set V) - 1 at h
    rw [h, hc]; omega
  have hcard_H : Hset.card = C2.card + 3 := by
    have hs2C2' : s2 ∉ C2 := hs2C2
    have hs1_2 : s1 ∉ insert s2 C2 := by simp [hs12, hs1C2]
    have hv_3 : v ∉ insert s1 (insert s2 C2) := by
      simp [show v ≠ s1 from fun h => hs1C1 (h ▸ hv),
            show v ≠ s2 from fun h => hs2C1 (h ▸ hv),
            Finset.disjoint_left.mp h12 hv]
    simp only [Hset, Finset.card_insert_of_notMem hv_3,
               Finset.card_insert_of_notMem hs1_2, Finset.card_insert_of_notMem hs2C2']
  have hcardV : Fintype.card V = C1.card + C2.card + 2 := by
    have hun : (C1 ∪ C2 ∪ {s1, s2} : Finset V) = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases hcover x with rfl | rfl | h1 | h2 <;> tauto
    have hd : Disjoint (C1 ∪ C2) ({s1, s2} : Finset V) := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_union.mp h1 with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      · rcases h2 with rfl | rfl <;> [exact hs1C1 h; exact hs2C1 h]
      · rcases h2 with rfl | rfl <;> [exact hs1C2 h; exact hs2C2 h]
    rw [← Finset.card_univ, ← hun, Finset.card_union_of_disjoint hd,
        Finset.card_union_of_disjoint h12, Finset.card_pair hs12]
  have hd_all : ∀ {X Y : List V}, (∀ x ∈ X, x ∉ Y) → X.Nodup → Y.Nodup → (X ++ Y).Nodup :=
    fun h hX hY => List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩
  -- Helper for endpoint case (`vs = start` of any Hamiltonian path `r` of `H`).
  have hstart : ∀ {u w : ↥(Hset : Set V)} (r : (G.induce (Hset : Set V)).Walk u w),
      r.IsHamiltonian → vs = u → ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
    intro u w r hr_ham hu_eq
    have hr_len : r.length + 1 = Hset.card := by
      have h := hr_ham.length_eq
      have hc : Fintype.card ↥(Hset : Set V) = Hset.card := Fintype.card_coe Hset; omega
    cases r with
    | nil => simp only [Walk.length_nil] at hr_len; omega
    | @cons _ nxt _ h_un r' =>
      have hvn : G.Adj v nxt.val := by
        have hv_eq : v = u.val := congrArg Subtype.val hu_eq
        rw [hv_eq]; exact h_un
      let rest : G.Walk nxt.val w.val := r'.map (Embedding.induce (Hset : Set V)).toHom
      have he : G.Adj (L1.getLast hL1_ne) nxt.val :=
        (hdom_either nxt.val (hv_nbr nxt hvn) _ (Finset.mem_toList.mp (List.getLast_mem hL1_ne))).symm
      let q : G.Walk (L1.head hL1_ne) w.val := p1.append (Walk.cons he rest)
      refine ⟨L1.head hL1_ne, w.val, q, ?_⟩
      rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
      have hlen_rest : rest.length = r'.length := by change (r'.map _).length = _; rw [Walk.length_map]
      have hlen_q : q.length = (C1.card - 1) + 1 + r'.length := by
        change (p1.append (Walk.cons he rest)).length = _
        rw [Walk.length_append, Walk.length_cons, hlen_rest]
        have hp1l : p1.length = C1.card - 1 := by
          have := congrArg List.length hp1; rw [Walk.length_support] at this
          have hL1c : L1.length = C1.card := Finset.length_toList C1; omega
        rw [hp1l]; omega
      have hC1_pos : 1 ≤ C1.card := Finset.card_pos.mpr ⟨v, hv⟩
      have hlen_r' : r'.length + 1 = Hset.card - 1 := by
        change (Walk.cons h_un r').length + 1 = Hset.card at hr_len
        rw [Walk.length_cons] at hr_len; omega
      refine ⟨?_, by omega⟩
      rw [Walk.isPath_def]
      have hsup : q.support = L1 ++ rest.support := by
        simp [q, Walk.support_append, Walk.support_cons, hp1]
      rw [hsup]
      have hrest_nd : rest.support.Nodup := by
        change (r'.map _).support.Nodup; rw [Walk.support_map]
        exact hr_ham.isPath.support_nodup.tail.map Subtype.val_injective
      have hrest_not_C1 : ∀ x ∈ rest.support, x ∉ C1 := fun x hx hC1 => by
        change x ∈ (r'.map _).support at hx; rw [Walk.support_map] at hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        have hyH : y.val ∈ Hset := Finset.mem_coe.mp y.property
        simp only [Hset, Finset.mem_insert] at hyH
        rcases hyH with h | h | h | h
        · have hyv : y = u := Subtype.ext (h.trans (congrArg Subtype.val hu_eq))
          subst hyv
          exact (List.nodup_cons.mp hr_ham.isPath.support_nodup).1 hy
        · exact hs1C1 (h ▸ hC1)
        · exact hs2C1 (h ▸ hC1)
        · exact Finset.disjoint_left.mp h12 hC1 h
      exact hd_all (fun x hx hr => hrest_not_C1 x hr (Finset.mem_toList.mp hx)) hL1_nd hrest_nd
  -- Case 1: `vs = a` (at start of `p`)!
  by_cases ha_eq : vs = a
  · exact hstart p hp_ham ha_eq
  -- Case 2: `vs = b` (at end of `p`)!
  by_cases hb_eq : vs = b
  · exact hstart p.reverse hp_ham.reverse hb_eq
  -- Case 3: `vs` is internal in `p` (`pref` ends at `vs`, `suff` starts at `vs`)!
  let pref : (G.induce (Hset : Set V)).Walk a vs := p.takeUntil vs hvs_mem
  let suff : (G.induce (Hset : Set V)).Walk vs b := p.dropUntil vs hvs_mem
  have hps_len : pref.length + suff.length = p.length := by
    have h := congrArg Walk.length (p.take_spec hvs_mem)
    rwa [Walk.length_append] at h
  have hpref_pos : 0 < pref.length := by
    by_contra h0
    exact ha_eq (Walk.eq_of_length_eq_zero (by omega : pref.length = 0)).symm
  have hsuff_pos : 0 < suff.length := by
    by_contra h0
    exact hb_eq (Walk.eq_of_length_eq_zero (by omega : suff.length = 0))
  let pre_v : (Hset : Set V) := pref.getVert (pref.length - 1)
  have hpre_adj : G.Adj pre_v.val v := by
    have ha1 := pref.adj_getVert_succ (show pref.length - 1 < pref.length by omega)
    have he : pref.length - 1 + 1 = pref.length := by omega
    rw [he, Walk.getVert_length] at ha1; exact ha1
  have hpre_s : pre_v.val = s1 ∨ pre_v.val = s2 := hv_nbr pre_v hpre_adj.symm
  let pre_mem : pre_v ∈ pref.support := pref.getVert_mem_support (pref.length - 1)
  let pref0 : (G.induce (Hset : Set V)).Walk a pre_v := pref.takeUntil pre_v pre_mem
  have hp_nd : (pref.support ++ suff.support.tail).Nodup := by
    have := congrArg Walk.support (p.take_spec hvs_mem)
    rw [Walk.support_append] at this
    change pref.support ++ suff.support.tail = p.support at this
    rw [this]; exact hp_ham.isPath.support_nodup
  -- Generalize `suff` head/tail via a local helper (avoids dependent `cases` on `b`).
  have hcons_decomp : ∀ {u w : ↥(Hset : Set V)} (s : (G.induce (Hset : Set V)).Walk u w),
      0 < s.length → ∃ (nxt : ↥(Hset : Set V)) (h : (G.induce (Hset : Set V)).Adj u nxt)
        (s0 : (G.induce (Hset : Set V)).Walk nxt w), s = Walk.cons h s0 := by
    intro u w s hs
    cases s with
    | nil => simp at hs
    | cons h s0 => exact ⟨_, h, s0, rfl⟩
  obtain ⟨nxt_v, h_vn, suff0, hsuff_eq⟩ := hcons_decomp suff hsuff_pos
  have hnxt_s : nxt_v.val = s1 ∨ nxt_v.val = s2 := hv_nbr nxt_v h_vn
  let q1 : G.Walk a.val pre_v.val := pref0.map (Embedding.induce (Hset : Set V)).toHom
  let q2 : G.Walk nxt_v.val b.val := suff0.map (Embedding.induce (Hset : Set V)).toHom
  have he1 : G.Adj pre_v.val (L1.head hL1_ne) :=
    hdom_either pre_v.val hpre_s _ (Finset.mem_toList.mp (List.head_mem hL1_ne))
  have he2 : G.Adj (L1.getLast hL1_ne) nxt_v.val :=
    (hdom_either nxt_v.val hnxt_s _ (Finset.mem_toList.mp (List.getLast_mem hL1_ne))).symm
  let q : G.Walk a.val b.val := q1.append (Walk.cons he1 (p1.append (Walk.cons he2 q2)))
  refine ⟨a.val, b.val, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  have hpref0_eq : pref0.length = pref.length - 1 := by
    have hp_pref : pref.IsPath := hp_ham.isPath.takeUntil hvs_mem
    have hpos : pref.getVert pref0.length = pref.getVert (pref.length - 1) := by
      have h1 := Walk.getVert_takeUntil pre_mem (le_refl pref0.length)
      rw [Walk.getVert_length pref0] at h1; exact h1.symm
    exact hp_pref.getVert_injOn (Walk.length_takeUntil_le_length pref pre_mem)
      (Nat.sub_le pref.length 1) hpos
  have hsuff_len : suff0.length + 1 = suff.length := by
    rw [hsuff_eq, Walk.length_cons]
  have hlen_q : q.length = pref0.length + 1 + (C1.card - 1) + 1 + suff0.length := by
    change (q1.append (Walk.cons he1 (p1.append (Walk.cons he2 q2)))).length = _
    simp only [Walk.length_append, Walk.length_cons]
    have hq1 : q1.length = pref0.length := by change (pref0.map _).length = _; rw [Walk.length_map]
    have hq2 : q2.length = suff0.length := by change (suff0.map _).length = _; rw [Walk.length_map]
    have hp1l : p1.length = C1.card - 1 := by
      have := congrArg List.length hp1; rw [Walk.length_support] at this
      have hL1c : L1.length = C1.card := Finset.length_toList C1; omega
    rw [hq1, hq2, hp1l]; omega
  have hC1_pos : 1 ≤ C1.card := Finset.card_pos.mpr ⟨v, hv⟩
  refine ⟨?_, by omega⟩
  rw [Walk.isPath_def]
  have hsup : q.support = q1.support ++ L1 ++ q2.support := by
    simp [q, Walk.support_append, Walk.support_cons, hp1, List.append_assoc]
  rw [hsup]
  have hsuff_sup : suff.support.tail = suff0.support := by rw [hsuff_eq]; rfl
  have hq1_nd : q1.support.Nodup := by
    change (pref0.map _).support.Nodup; rw [Walk.support_map]
    exact ((hp_ham.isPath.takeUntil hvs_mem).takeUntil pre_mem).support_nodup.map Subtype.val_injective
  have hq2_nd : q2.support.Nodup := by
    change (suff0.map _).support.Nodup; rw [Walk.support_map]
    exact (hsuff_sup ▸ (List.nodup_append.mp hp_nd).2.1).map Subtype.val_injective
  have hnot_C1 : ∀ y : (Hset : Set V), y ≠ vs → y.val ∉ C1 := fun y hne hC1 => by
    have hyH : y.val ∈ Hset := Finset.mem_coe.mp y.property
    simp only [Hset, Finset.mem_insert] at hyH
    rcases hyH with h | h | h | h
    · exact hne (Subtype.ext h)
    · exact hs1C1 (h ▸ hC1)
    · exact hs2C1 (h ▸ hC1)
    · exact Finset.disjoint_left.mp h12 hC1 h
  have hq1_not_vs : ∀ y ∈ pref0.support, y ≠ vs := fun y hy heq => by
    subst heq
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    have hi_pref : pref.getVert i = pref.getVert pref.length := by
      rw [Walk.getVert_length pref]
      exact (Walk.getVert_takeUntil pre_mem hi_le).symm.trans hi_eq
    have hcontra := (hp_ham.isPath.takeUntil hvs_mem).getVert_injOn
      (show i ≤ pref.length by omega) (le_refl pref.length) hi_pref
    omega
  have hq2_not_vs : ∀ y ∈ suff0.support, y ≠ vs := fun y hy heq => by
    subst heq
    exact (List.nodup_append.mp hp_nd).2.2 vs (Walk.end_mem_support pref) vs (hsuff_sup ▸ hy) rfl
  have h1 := hd_all (fun x hx h2 => by
    change x ∈ L1 at hx; change x ∈ (suff0.map _).support at h2
    rw [Walk.support_map] at h2
    rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
    exact hnot_C1 y (hq2_not_vs y hy) (Finset.mem_toList.mp hx)) hL1_nd hq2_nd
  have h2 := hd_all (fun x hx hb => by
    change x ∈ (pref0.map _).support at hx; rw [Walk.support_map] at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases List.mem_append.mp hb with h | h
    · exact hnot_C1 y (hq1_not_vs y hy) (Finset.mem_toList.mp h)
    · change y.val ∈ (suff0.map _).support at h; rw [Walk.support_map] at h
      rcases List.mem_map.mp h with ⟨y2, hy2, he⟩
      have hy_eq : y2 = y := Subtype.ext he; rw [hy_eq] at hy2
      exact (List.nodup_append.mp hp_nd).2.2 y (Walk.support_takeUntil_subset_support pref pre_mem hy)
        y (hsuff_sup ▸ hy2) rfl) hq1_nd h1
  simpa only [List.append_assoc] using h2

end ProofGen.Conjecture199.Kappa2Tree4CliqueReduce
