import Mathlib.Algebra.Group.Fin.Basic
import ProofGen.Conjecture199.Conjecture199BJCompExc

/-!
# WOWII Conjecture 199 - cyclic rotation dictionary (Module #61)

Rotating the starting point of the cyclic index set (`rotCyc cyc s i = cyc (i + s)`)
preserves longest cycles, attachment indices up to translation, and the sets
`U`, `W`, `p`, `q`.  The translation satisfies
`cSucc (i + s) = cSucc i + s` and `cPred (i + s) = cPred i + s`, and
`fdist` is translation invariant.  Consequently `IsNextAtt` is transported
by rotation, which lets us apply index-specific lemmas (such as Lemmas 8, 9,
12, 13) to an arbitrary cyclic position.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompRotate

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompExc

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Translation of the cyclic index set -/

lemma cSucc_add {L : ℕ} (i s : Fin L) : cSucc (i + s) = cSucc i + s := by
  apply Fin.ext
  simp only [cSucc, Fin.val_add]
  rw [Nat.mod_add_mod (i.val + s.val) L 1, Nat.mod_add_mod (i.val + 1) L s.val]
  congr 1
  omega

lemma cPred_add {L : ℕ} (i s : Fin L) : cPred (i + s) = cPred i + s := by
  apply cSucc_injective
  rw [cSucc_cPred, cSucc_add, cSucc_cPred]

lemma next_iter_add {L : ℕ} (t : ℕ) (a s : Fin L) :
    (next^[t]) (a + s) = (next^[t]) a + s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact cSucc_add ((next^[t]) a) s

lemma fdist_add_shift {L : ℕ} (a b s : Fin L) :
    fdist (a + s) (b + s) = fdist a b := by
  have h1 := next_iter_fdist (a + s) (b + s)
  rw [next_iter_add] at h1
  have h2 : (next^[fdist (a + s) (b + s)]) a = b := add_right_cancel h1
  have h3 : (next^[fdist a b]) a = b := next_iter_fdist a b
  exact (next_iter_eq_iff (fdist_lt _ _) (fdist_lt _ _)).mp (h2.trans h3.symm)

/-- Cyclic rotation of the cycle: `rotCyc cyc s i = cyc (i + s)`. -/
noncomputable def rotCyc {L : ℕ} (cyc : Fin L → V) (s : Fin L) : Fin L → V :=
  fun i => cyc (i + s)

lemma rotCyc_apply {L : ℕ} (cyc : Fin L → V) (s i : Fin L) :
    rotCyc cyc s i = cyc (i + s) := rfl

lemma isLongestCycle_rotCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) (s : Fin L) :
    IsLongestCycle G L (rotCyc cyc s) := by
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  refine ⟨⟨hL, ?_, ?_⟩, hmax.2⟩
  · intro a b hab
    exact add_right_cancel (hinj hab)
  · intro i
    simpa only [rotCyc, cSucc_add] using hadj (i + s)

/-! ## Attachment indices and consecutive attachments -/

lemma attIdx_rotCyc_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L) (i : Fin L) :
    AttIdx G (rotCyc cyc s) H i ↔ AttIdx G cyc H (i + s) := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, by simpa [rotCyc] using h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, by simpa [rotCyc] using h⟩

lemma mem_AttSet_rotCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L) (i : Fin L) :
    i ∈ AttSet G (rotCyc cyc s) H ↔ i + s ∈ AttSet G cyc H := by
  rw [mem_AttSet, mem_AttSet, attIdx_rotCyc_iff]

lemma card_AttSet_rotCyc {G : SimpleGraph V} {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (s : Fin L) :
    (AttSet G (rotCyc cyc s) H).card = (AttSet G cyc H).card := by
  classical
  by_cases hL : L = 0
  · subst L
    simp [AttSet]
  · haveI : NeZero L := ⟨hL⟩
    have hbij : (AttSet G (rotCyc cyc s) H).image (fun i : Fin L => i + s) =
        AttSet G cyc H := by
      ext j
      constructor
      · intro hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact (mem_AttSet_rotCyc s i).mp hi
      · intro hj
        refine Finset.mem_image.mpr ⟨j - s, ?_, sub_add_cancel j s⟩
        exact (mem_AttSet_rotCyc s (j - s)).mpr (by simpa [sub_add_cancel] using hj)
    rw [← hbij, Finset.card_image_of_injective]
    intro a b hab
    exact add_right_cancel hab

lemma isNextAtt_rotCyc_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L) (a b : Fin L) :
    IsNextAtt G (rotCyc cyc s) H a b ↔ IsNextAtt G cyc H (a + s) (b + s) := by
  classical
  haveI : NeZero L := ⟨by rintro h0; subst h0; exact Fin.elim0 a⟩
  unfold IsNextAtt
  constructor
  · rintro ⟨ha, hb, hne, hmin⟩
    refine ⟨(attIdx_rotCyc_iff s a).mp ha, (attIdx_rotCyc_iff s b).mp hb, ?_, ?_⟩
    · intro heq
      exact hne (add_right_cancel heq)
    · intro c' hc' hca'
      have hrotc : AttIdx G (rotCyc cyc s) H (c' - s) := by
        rw [attIdx_rotCyc_iff]
        simpa [sub_add_cancel] using hc'
      have hne0 : c' - s ≠ a := by
        intro heq
        apply hca'
        rw [← sub_add_cancel c' s, heq]
      have hm := hmin (c' - s) hrotc hne0
      rw [fdist_add_shift a b s]
      have hc'eq : c' = (c' - s) + s := (sub_add_cancel c' s).symm
      rw [hc'eq, fdist_add_shift a (c' - s) s]
      exact hm
  · rintro ⟨ha, hb, hne, hmin⟩
    refine ⟨(attIdx_rotCyc_iff s a).mpr ha, (attIdx_rotCyc_iff s b).mpr hb, ?_, ?_⟩
    · intro heq
      exact hne (by rw [heq])
    · intro c hc hca
      have hcs : AttIdx G cyc H (c + s) := (attIdx_rotCyc_iff s c).mp hc
      have hnes : c + s ≠ a + s := by
        intro heq
        exact hca (add_right_cancel heq)
      have hm := hmin (c + s) hcs hnes
      simpa [fdist_add_shift] using hm

/-! ## The four endpoint sets are rotation invariant -/

lemma mem_USucc_rotCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L) (v : V) :
    v ∈ USucc G (rotCyc cyc s) H ↔ v ∈ USucc G cyc H := by
  classical
  by_cases hL : L = 0
  · subst L
    simp [USucc]
  · haveI : NeZero L := ⟨hL⟩
    rw [mem_USucc, mem_USucc]
    constructor
    · rintro ⟨a, ha, hEq⟩
      refine ⟨a + s, (attIdx_rotCyc_iff s a).mp ha, ?_⟩
      simpa only [rotCyc, ← cSucc_add] using hEq
    · rintro ⟨b, hb, hEq⟩
      refine ⟨b - s, ?_, ?_⟩
      · rw [attIdx_rotCyc_iff]
        simpa [sub_add_cancel] using hb
      · simp only [rotCyc]
        rw [← cSucc_add (b - s) s, sub_add_cancel]
        exact hEq

lemma mem_WPred_rotCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L) (v : V) :
    v ∈ WPred G (rotCyc cyc s) H ↔ v ∈ WPred G cyc H := by
  classical
  by_cases hL : L = 0
  · subst L
    simp [WPred, AttSet]
  · haveI : NeZero L := ⟨hL⟩
    rw [mem_WPred, mem_WPred]
    constructor
    · rintro ⟨a, ha, hEq⟩
      refine ⟨a + s, (attIdx_rotCyc_iff s a).mp ha, ?_⟩
      simpa only [rotCyc, ← cPred_add] using hEq
    · rintro ⟨b, hb, hEq⟩
      refine ⟨b - s, ?_, ?_⟩
      · rw [attIdx_rotCyc_iff]
        simpa [sub_add_cancel] using hb
      · simp only [rotCyc]
        rw [← cPred_add (b - s) s, sub_add_cancel]
        exact hEq

lemma mem_PSucc_rotCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L) (v : V) :
    v ∈ PSucc G (rotCyc cyc s) H ↔ v ∈ PSucc G cyc H := by
  classical
  by_cases hL : L = 0
  · subst L
    simp [PSucc]
  · haveI : NeZero L := ⟨hL⟩
    rw [mem_PSucc, mem_PSucc]
    constructor
    · rintro ⟨a, ha, hEq⟩
      refine ⟨a + s, (attIdx_rotCyc_iff s a).mp ha, ?_⟩
      simp only [rotCyc, ← cSucc_add] at hEq
      exact hEq
    · rintro ⟨b, hb, hEq⟩
      refine ⟨b - s, ?_, ?_⟩
      · rw [attIdx_rotCyc_iff]
        simpa [sub_add_cancel] using hb
      · simp only [rotCyc]
        rw [← cSucc_add (cSucc (b - s)) s, ← cSucc_add (b - s) s, sub_add_cancel]
        exact hEq

lemma mem_QPred_rotCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L) (v : V) :
    v ∈ QPred G (rotCyc cyc s) H ↔ v ∈ QPred G cyc H := by
  classical
  by_cases hL : L = 0
  · subst L
    simp [QPred]
  · haveI : NeZero L := ⟨hL⟩
    rw [mem_QPred, mem_QPred]
    constructor
    · rintro ⟨a, ha, hEq⟩
      refine ⟨a + s, (attIdx_rotCyc_iff s a).mp ha, ?_⟩
      simp only [rotCyc, ← cPred_add] at hEq
      exact hEq
    · rintro ⟨b, hb, hEq⟩
      refine ⟨b - s, ?_, ?_⟩
      · rw [attIdx_rotCyc_iff]
        simpa [sub_add_cancel] using hb
      · simp only [rotCyc]
        rw [← cPred_add (cPred (b - s)) s, ← cPred_add (b - s) s, sub_add_cancel]
        exact hEq

lemma USucc_rotCyc {G : SimpleGraph V} {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (s : Fin L) :
    USucc G (rotCyc cyc s) H = USucc G cyc H := by
  ext v
  exact mem_USucc_rotCyc s v

lemma WPred_rotCyc {G : SimpleGraph V} {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (s : Fin L) :
    WPred G (rotCyc cyc s) H = WPred G cyc H := by
  ext v
  exact mem_WPred_rotCyc s v

lemma PSucc_rotCyc {G : SimpleGraph V} {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (s : Fin L) :
    PSucc G (rotCyc cyc s) H = PSucc G cyc H := by
  ext v
  exact mem_PSucc_rotCyc s v

lemma QPred_rotCyc {G : SimpleGraph V} {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (s : Fin L) :
    QPred G (rotCyc cyc s) H = QPred G cyc H := by
  ext v
  exact mem_QPred_rotCyc s v

end ProofGen.Conjecture199.BJCompRotate
