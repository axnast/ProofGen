import ProofGen.Conjecture199.Conjecture199L1Base

open List

namespace ProofGen.Conjecture199.L1

/-!
# The splice lemma (corrected Lemma A of the Hamiltonian descent)

W10's reconstruction of Lemma A replaced the arc `[y_i^r .. y_j^s]` of `C'` by the
black edge `y_i^r y_j^s` and kept the rest of `C'`, which drops the interior vertices
of the arc.  The correct argument (already present in W9 §3, Lemma 3) re-splices
*all* the segments through the clique `N_{G'}(x)`:

start at `x`, traverse `P_i` completely ending at `u = y_i^r`, jump along the black
edge to `v = y_j^s`, traverse `P_j` completely, then traverse every other segment,
joining consecutive segments by edges inside `N(x)` (which are edges of `G'`), and
return to `x`.

This file formalizes the combinatorial core of that construction, with no `sorry`.
-/

/-- Which end of a segment. -/
inductive SegEnd where
  | head
  | last
  deriving DecidableEq

/-- A nonempty segment (a path component of the cycle minus its blue edges). -/
structure Block (α : Type*) where
  l : List α
  ne : l ≠ []

namespace Block

variable {α : Type*}

instance : Coe (Block α) (List α) := ⟨Block.l⟩

/-- First vertex. -/
def head (B : Block α) : α := B.l.head B.ne

/-- Last vertex. -/
def last (B : Block α) : α := B.l.getLast B.ne

/-- The vertex at the chosen end. -/
def pick (B : Block α) : SegEnd → α
  | SegEnd.head => B.head
  | SegEnd.last => B.last

/-- The block oriented so that it *ends* at the chosen end. -/
def orientTo (B : Block α) : SegEnd → List α
  | SegEnd.last => B.l
  | SegEnd.head => B.l.reverse

/-- The block oriented so that it *starts* at the chosen end. -/
def orientFrom (B : Block α) : SegEnd → List α
  | SegEnd.head => B.l
  | SegEnd.last => B.l.reverse

lemma head_eq (B : Block α) : B.head = B.l.head B.ne := rfl
lemma last_eq (B : Block α) : B.last = B.l.getLast B.ne := rfl

@[simp] lemma pick_head (B : Block α) : B.pick .head = B.head := rfl
@[simp] lemma pick_last (B : Block α) : B.pick .last = B.last := rfl
@[simp] lemma orientTo_last (B : Block α) : B.orientTo .last = B.l := rfl
@[simp] lemma orientTo_head (B : Block α) : B.orientTo .head = B.l.reverse := rfl
@[simp] lemma orientFrom_head (B : Block α) : B.orientFrom .head = B.l := rfl
@[simp] lemma orientFrom_last (B : Block α) : B.orientFrom .last = B.l.reverse := rfl

lemma orientFrom_eq_reverse_orientTo (B : Block α) (e : SegEnd) :
    B.orientFrom e = (B.orientTo e).reverse := by
  cases e <;> simp

lemma orientTo_perm (B : Block α) (e : SegEnd) : (B.orientTo e).Perm B.l := by
  cases e
  · exact List.reverse_perm B.l
  · exact List.Perm.refl B.l

lemma orientFrom_perm (B : Block α) (e : SegEnd) : (B.orientFrom e).Perm B.l := by
  cases e
  · exact List.Perm.refl B.l
  · exact List.reverse_perm B.l

lemma orientTo_nodup (B : Block α) (h : B.l.Nodup) (e : SegEnd) : (B.orientTo e).Nodup := by
  cases e
  · simpa [List.Nodup, ne_comm] using h.reverse
  · exact h

lemma orientFrom_nodup (B : Block α) (h : B.l.Nodup) (e : SegEnd) : (B.orientFrom e).Nodup := by
  rw [orientFrom_eq_reverse_orientTo]
  simpa [List.Nodup, ne_comm] using (orientTo_nodup B h e).reverse

lemma orientTo_ne (B : Block α) (e : SegEnd) : B.orientTo e ≠ [] := by
  cases e
  · simpa using B.ne
  · simpa using B.ne

lemma orientFrom_ne (B : Block α) (e : SegEnd) : B.orientFrom e ≠ [] := by
  cases e
  · simpa using B.ne
  · simpa using B.ne

lemma last_orientTo (B : Block α) (e : SegEnd) :
    (B.orientTo e).getLast (B.orientTo_ne e) = B.pick e := by
  cases e <;> simp [Block.pick, Block.head, Block.last]

lemma head_orientFrom (B : Block α) (e : SegEnd) :
    (B.orientFrom e).head (B.orientFrom_ne e) = B.pick e := by
  cases e <;> simp [Block.pick, Block.head, Block.last]

lemma head_orientTo : ∀ (B : Block α) (e : SegEnd),
    (B.orientTo e).head (B.orientTo_ne e) = B.head
    ∨ (B.orientTo e).head (B.orientTo_ne e) = B.last
  | B, .head => by
    right
    simp [Block.orientTo, Block.head_eq, Block.last_eq, List.head_reverse]
  | B, .last => by
    left
    simp [Block.orientTo, Block.head_eq]

lemma getLast_orientFrom : ∀ (B : Block α) (e : SegEnd),
    (B.orientFrom e).getLast (B.orientFrom_ne e) = B.head
    ∨ (B.orientFrom e).getLast (B.orientFrom_ne e) = B.last
  | B, .head => by
    right
    simp [Block.orientFrom, Block.last_eq]
  | B, .last => by
    left
    simp [Block.orientFrom, Block.head_eq, Block.last_eq, List.getLast_reverse]

lemma pick_mem (B : Block α) (e : SegEnd) : B.pick e ∈ B.l := by
  cases e
  · exact List.head_mem B.ne
  · exact List.getLast_mem B.ne

lemma pick_mem_orientTo (B : Block α) (e : SegEnd) : B.pick e ∈ B.orientTo e := by
  cases e
  · rw [orientTo_head, pick_head, head_eq]
    exact List.mem_reverse.mpr (List.head_mem B.ne)
  · rw [orientTo_last, pick_last, last_eq]
    exact List.getLast_mem B.ne

lemma pick_mem_orientFrom (B : Block α) (e : SegEnd) : B.pick e ∈ B.orientFrom e := by
  cases e
  · rw [orientFrom_head, pick_head, head_eq]
    exact List.head_mem B.ne
  · rw [orientFrom_last, pick_last, last_eq]
    exact List.mem_reverse.mpr (List.getLast_mem B.ne)

/-- Flattening a list of blocks. -/
def flatten : List (Block α) → List α
  | [] => []
  | B :: rest => B.l ++ flatten rest

@[simp] lemma flatten_nil : flatten ([] : List (Block α)) = ([] : List α) := rfl
@[simp] lemma flatten_cons (B : Block α) (rest : List (Block α)) :
    flatten (B :: rest) = B.l ++ flatten rest := rfl

lemma flatten_eq_map_flatten (Bs : List (Block α)) :
    flatten Bs = (Bs.map (fun B => B.l)).flatten := by
  induction Bs with
  | nil => rfl
  | cons B rest ih => simp [ih]

lemma perm_flatten {Bs Bs' : List (Block α)} (h : Bs.Perm Bs') : flatten Bs ~ flatten Bs' := by
  rw [flatten_eq_map_flatten, flatten_eq_map_flatten]
  exact (h.map _).flatten

lemma mem_flatten {a : α} {Bs : List (Block α)} : a ∈ flatten Bs ↔ ∃ B ∈ Bs, a ∈ B.l := by
  induction Bs with
  | nil => simp
  | cons B rest ih => simp [ih]

lemma head_mem_flatten (B : Block α) {Bs : List (Block α)} (h : B ∈ Bs) : B.head ∈ flatten Bs :=
  mem_flatten.mpr ⟨B, h, B.l.head_mem B.ne⟩

lemma last_mem_flatten (B : Block α) {Bs : List (Block α)} (h : B ∈ Bs) : B.last ∈ flatten Bs :=
  mem_flatten.mpr ⟨B, h, B.l.getLast_mem B.ne⟩

lemma flatten_ne_nil {Bs : List (Block α)} (h : Bs ≠ []) : flatten Bs ≠ [] := by
  cases Bs with
  | nil => exact absurd rfl h
  | cons B rest => exact List.append_ne_nil_of_left_ne_nil B.ne _

end Block

/-! ## Consecutive pairs and counting -/

section Count

variable {α : Type*} (P : α → α → Prop) [DecidableRel P]

/-- Consecutive pairs of a list. -/
def consPairs : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: consPairs (b :: t)

lemma consPairs_zip_tail (L : List α) : consPairs L = L.zip L.tail := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [consPairs, List.tail_cons, List.zip_cons_cons]
      rw [List.tail_cons] at ih
      rw [ih]

/-- Appending a single vertex to a `P`-path. -/
lemma ListAdj.append_singleton {L : List α} {a : α} (h : ListAdj P L) (hL : L ≠ [])
    (hla : P (L.getLast hL) a) : ListAdj P (L ++ [a]) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons b t ih =>
    cases t with
    | nil =>
      simp only [List.singleton_append, List.getLast_singleton] at hla ⊢
      exact ⟨hla, trivial⟩
    | cons c t =>
      simp only [List.cons_append, List.getLast_cons (List.cons_ne_nil c t)] at hla ⊢
      exact ⟨h.1, ih h.2 (List.cons_ne_nil c t) hla⟩

lemma getLast_proof_irrel : ∀ (l : List α) (h1 h2 : l ≠ []), l.getLast h1 = l.getLast h2
  | [], h1, _ => absurd rfl h1
  | [a], _, _ => rfl
  | a :: b :: t, h1, h2 => by
      rw [List.getLast_cons (List.cons_ne_nil b t)]

/-- Consecutive pairs of a concatenation, for nonempty parts. -/
lemma consPairs_append {U V : List α} (hU : U ≠ []) (hV : V ≠ []) :
    consPairs (U ++ V) = consPairs U ++ [(U.getLast hU, V.head hV)] ++ consPairs V := by
  induction U with
  | nil => exact absurd rfl hU
  | cons u t ih =>
    cases t with
    | nil =>
      cases V with
      | nil => exact absurd rfl hV
      | cons v V' => simp [consPairs]
    | cons u' t =>
      have hU' : u' :: t ≠ [] := List.cons_ne_nil _ _
      have IH := ih hU'
      simp only [List.cons_append, consPairs]
      rw [show u' :: (t ++ V) = (u' :: t) ++ V from rfl, IH]
      rw [show (u :: u' :: t).getLast (List.cons_ne_nil u (u' :: t)) = (u' :: t).getLast hU' from
        List.getLast_cons hU']

/-- Cyclic consecutive pairs of a list: consecutive pairs plus the closing pair. -/
def cycPairs : List α → List (α × α)
  | [] => []
  | a :: t => consPairs (a :: t) ++ [((a :: t).getLast (List.cons_ne_nil a t), a)]

/-- Number of cyclic consecutive pairs that are not `P`-related. -/
def countNotP (L : List α) : ℕ :=
  (cycPairs L).countP (fun p => !decide (P p.1 p.2))

lemma cycPairs_cons (x : α) {F : List α} (hF : F ≠ []) :
    cycPairs (x :: F) = (x, F.head hF) :: (consPairs F ++ [(F.getLast hF, x)]) := by
  cases F with
  | nil => exact absurd rfl hF
  | cons f t =>
    simp only [cycPairs, consPairs, List.head_cons]
    rw [List.getLast_cons (List.cons_ne_nil f t)]
    exact congrArg (fun y => (x, f) :: (consPairs (f :: t) ++ [(y, x)]))
      (getLast_proof_irrel (f :: t) _ _)

lemma ListAdj.countP_consPairs {B : List α} (h : ListAdj P B) :
    (consPairs B).countP (fun p => !decide (P p.1 p.2)) = 0 := by
  induction B with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      rw [consPairs, List.countP_cons]
      have hab : P a b := h.1
      have h0 : (if (!decide (P (a, b).1 (a, b).2)) = true then 1 else 0) = 0 := by
        rw [show (a, b).1 = a from rfl, show (a, b).2 = b from rfl, decide_eq_true hab]
        rfl
      rw [h0, Nat.add_zero]
      exact ih h.2

/-- The chain of consecutive pairs inside blocks, plus the joins between consecutive
blocks, of a list of blocks. -/
def chainPairs : List (Block α) → List (α × α)
  | [] => []
  | [B] => consPairs B.l
  | B :: C :: rest => consPairs B.l ++ [(B.last, C.head)] ++ chainPairs (C :: rest)

lemma consPairs_flatten {Bs : List (Block α)} (hBs : Bs ≠ []) :
    consPairs (Block.flatten Bs) = chainPairs Bs := by
  induction Bs with
  | nil => exact absurd rfl hBs
  | cons B rest ih =>
    cases rest with
    | nil => simp [chainPairs]
    | cons C rest' =>
      have hR : Block.flatten (C :: rest') ≠ [] := Block.flatten_ne_nil (List.cons_ne_nil _ _)
      rw [Block.flatten_cons, consPairs_append B.ne hR]
      rw [ih (List.cons_ne_nil C rest')]
      have hhead : (Block.flatten (C :: rest')).head hR = C.head := by
        rw [Block.head_eq]
        exact List.head_append_left C.ne
      rw [hhead]
      rfl

lemma chainPairs_notP_le {Bs : List (Block α)} (hBs : Bs ≠ [])
    (hseg : ∀ B ∈ Bs, ListAdj P B.l) :
    (chainPairs Bs).countP (fun p => !decide (P p.1 p.2)) ≤ Bs.length - 1 := by
  induction Bs with
  | nil => exact absurd rfl hBs
  | cons B rest ih =>
    cases rest with
    | nil =>
      have h0 := ListAdj.countP_consPairs P (hseg B (by simp))
      simp only [chainPairs, List.length_cons, List.length_nil, Nat.add_one_sub_one]
      omega
    | cons C rest' =>
      have hpos : C :: rest' ≠ [] := List.cons_ne_nil _ _
      have hseg' : ∀ D ∈ C :: rest', ListAdj P D.l := fun D hD => hseg D (by simp [hD])
      have hB0 := ListAdj.countP_consPairs P (hseg B (by simp))
      have hIH := ih hpos hseg'
      have hsingle : List.countP (fun p => !decide (P p.1 p.2)) [(B.last, C.head)]
          = (!decide (P B.last C.head)).toNat := by
        rw [List.countP_cons]
        cases h : !decide (P B.last C.head) <;> simp
      have hbad : (!decide (P B.last C.head)).toNat ≤ 1 := by
        cases h : !decide (P B.last C.head) <;> simp
      have hposlen : 1 ≤ (C :: rest').length := by cases rest' <;> simp
      have hlen : (B :: C :: rest').length = (C :: rest').length + 1 := rfl
      simp only [chainPairs, List.countP_append]
      rw [hB0, Nat.zero_add, hsingle]
      omega

end Count

/-! ## The main splice lemma -/

section Main

variable {α : Type*} (P K : α → α → Prop) [DecidableRel P]

/-- All consecutive pairs of a `P`-path are `P`. -/
lemma ListAdj.forall_mem_consPairs {L : List α} (h : ListAdj P L) :
    ∀ p ∈ consPairs L, P p.1 p.2 := by
  induction L with
  | nil => intro p hp; exact absurd hp (by simp [consPairs])
  | cons a t ih =>
    cases t with
    | nil => intro p hp; exact absurd hp (by simp [consPairs])
    | cons b t =>
      intro p hp
      rw [consPairs] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact h.1
      · exact ih h.2 p hp'

/-- Reversing a `P`-path is a `P`-path when `P` is symmetric. -/
lemma ListAdj.reverse {L : List α} (h : ListAdj P L) (hPsym : ∀ a b, P a b → P b a) :
    ListAdj P L.reverse := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      rw [List.reverse_cons]
      have hrec := ih h.2
      have hrev : (b :: t).reverse ≠ [] := by simp
      have hla : P ((b :: t).reverse.getLast hrev) a := by
        rw [List.getLast_reverse]
        exact hPsym _ _ h.1
      exact ListAdj.append_singleton P hrec hrev hla

lemma countP_consPairs_append_of_P {U V : List α} (hU : U ≠ []) (hV : V ≠ [])
    (hUV : P (U.getLast hU) (V.head hV)) :
    (consPairs (U ++ V)).countP (fun p => !decide (P p.1 p.2))
      ≤ (consPairs U).countP (fun p => !decide (P p.1 p.2))
        + (consPairs V).countP (fun p => !decide (P p.1 p.2)) := by
  rw [consPairs_append hU hV, List.countP_append, List.countP_append]
  have h0 : List.countP (fun p : α × α => !decide (P p.1 p.2)) [(U.getLast hU, V.head hV)] = 0 := by
    rw [List.countP_cons]
    have h1 : decide (P (U.getLast hU, V.head hV).1 (U.getLast hU, V.head hV).2) = true := by
      rw [show (U.getLast hU, V.head hV).1 = U.getLast hU from rfl,
        show (U.getLast hU, V.head hV).2 = V.head hV from rfl]
      exact decide_eq_true hUV
    rw [h1]
    simp
  rw [h0, Nat.add_zero]

lemma countP_consPairs_append_le {U V : List α} (hU : U ≠ []) (hV : V ≠ []) :
    (consPairs (U ++ V)).countP (fun p => !decide (P p.1 p.2))
      ≤ (consPairs U).countP (fun p => !decide (P p.1 p.2)) + 1
        + (consPairs V).countP (fun p => !decide (P p.1 p.2)) := by
  rw [consPairs_append hU hV, List.countP_append, List.countP_append]
  have h0 : List.countP (fun p : α × α => !decide (P p.1 p.2)) [(U.getLast hU, V.head hV)] ≤ 1 := by
    rw [List.countP_cons]
    split <;> simp
  omega

/-- Joins and block-internal pairs of `chainPairs` are `P` or `K`. -/
lemma chainPairs_adj {Bs : List (Block α)} (hnd : (Block.flatten Bs).Nodup)
    (hK : ∀ a, a ∈ Block.flatten Bs → ∀ b, b ∈ Block.flatten Bs → a ≠ b → K a b)
    (hseg : ∀ C ∈ Bs, ListAdj P C.l) :
    ∀ p ∈ chainPairs Bs, P p.1 p.2 ∨ K p.1 p.2 := by
  induction Bs with
  | nil => intro p hp; exact absurd hp (by simp [chainPairs])
  | cons B rest ih =>
    cases rest with
    | nil =>
      intro p hp
      rw [chainPairs] at hp
      exact Or.inl (ListAdj.forall_mem_consPairs P (hseg B (by simp)) p hp)
    | cons C rest' =>
      rw [Block.flatten_cons] at hnd
      obtain ⟨hBnod, hrestnod, hdisj⟩ := List.nodup_append.mp hnd
      have hBC : B.last ≠ C.head :=
        hdisj _ (List.getLast_mem B.ne) _ (Block.head_mem_flatten C (by simp))
      have hsegrest : ∀ D ∈ C :: rest', ListAdj P D.l := fun D hD => hseg D (by simp [hD])
      have hKrest : ∀ a, a ∈ Block.flatten (C :: rest') →
          ∀ b, b ∈ Block.flatten (C :: rest') → a ≠ b → K a b := by
        intro a ha b hb hab
        have ha' : a ∈ Block.flatten (B :: C :: rest') :=
          Block.mem_flatten.mpr (let ⟨D, hD, hx⟩ := Block.mem_flatten.mp ha; ⟨D, by simp [hD], hx⟩)
        have hb' : b ∈ Block.flatten (B :: C :: rest') :=
          Block.mem_flatten.mpr (let ⟨D, hD, hx⟩ := Block.mem_flatten.mp hb; ⟨D, by simp [hD], hx⟩)
        exact hK a ha' b hb' hab
      have hIH := ih hrestnod hKrest hsegrest
      intro p hp
      rw [chainPairs] at hp
      rcases List.mem_append.mp hp with hp' | hp'
      · rcases List.mem_append.mp hp' with hp'' | hp''
        · exact Or.inl (ListAdj.forall_mem_consPairs P (hseg B (by simp)) p hp'')
        · rw [List.mem_singleton] at hp''
          rw [hp'']
          exact Or.inr (hK _ (Block.last_mem_flatten B (by simp))
            _ (Block.head_mem_flatten C (by simp)) hBC)
      · exact hIH p hp'

end Main

end ProofGen.Conjecture199.L1
