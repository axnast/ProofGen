import ProofGen.Conjecture199.Conjecture199ConeTraceableFourWay

/-!
# WOWII Conjecture 199 — Zero-`hsingle` Branch 4 (`(µ)/(φ)` Dichotomy) `G`-Pullback (Module #236)

Directly pulls **Branch 4** (`¬ IsExcVertex (Cone G) cyc H x` with the `(µ)/(φ)`
dichotomy) of `ConeTraceableFourWay.lemmaV_unconditional_exact_split` (Module #109)
down to the original graph `G = Cone G - {none}`:

Using `none ∉ USucc (Cone G) cyc H` and `none ∉ WPred (Cone G) cyc H` (both proved
unconditionally in Module #109!):
- **`x = some vx`** for some `vx : V`,
- In `(µ)` for `x ∈ WPred`: `u ∈ USucc \ Ustar x` satisfies **`u = some vu`** (and
  if `p ≠ none`, `p = some vp ∧ G.Adj vp vu`),
- In `(φ)` for `x ∈ WPred`: `p1 ≠ p2 ∈ Pstar x` satisfy `(Cone G).Adj p1 p2`
  (and whenever `p1 ≠ none ∧ p2 ≠ none`, `G.Adj vp1 vp2`),
- Dual statements hold verbatim for `x ∈ USucc` with `w = some vw ∈ WPred \ Ustar`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeBranch4

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompFinalDichotomy
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eq_some_of_ne_none {x : Option V} (hx : x ≠ none) :
    ∃ v : V, x = some v := by
  cases x with
  | none => exact absurd rfl hx
  | some v => exact ⟨v, rfl⟩

/-- **Zero-`hsingle` Branch 4 `(µ)/(φ)` pullback to `G = Cone G - {none}` (Module #236).** -/
theorem cone_branch4_drop_none {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hnone_U : (none : Option V) ∉ USucc (Cone G) cyc H)
    (hnone_W : (none : Option V) ∉ WPred (Cone G) cyc H)
    {x : Option V}
    (hxUW : x ∈ USucc (Cone G) cyc H ∪ WPred (Cone G) cyc H)
    (hnotExc : ¬ IsExcVertex (Cone G) cyc H x)
    (hdich : (x ∈ WPred (Cone G) cyc H ∧
              ((∃ p ∈ Pstar (Cone G) cyc H x,
                  ∃ u ∈ USucc (Cone G) cyc H \ Ustar (Cone G) cyc H x,
                    (Cone G).Adj p u) ∨
               (∃ p1 ∈ Pstar (Cone G) cyc H x,
                  ∃ p2 ∈ Pstar (Cone G) cyc H x,
                    p1 ≠ p2 ∧ (Cone G).Adj p1 p2))) ∨
             (x ∈ USucc (Cone G) cyc H ∧
              ((∃ q ∈ Pstar (Cone G) (revCyc cyc) H x,
                  ∃ w ∈ WPred (Cone G) cyc H \ Ustar (Cone G) (revCyc cyc) H x,
                    (Cone G).Adj q w) ∨
               (∃ q1 ∈ Pstar (Cone G) (revCyc cyc) H x,
                  ∃ q2 ∈ Pstar (Cone G) (revCyc cyc) H x,
                    q1 ≠ q2 ∧ (Cone G).Adj q1 q2)))) :
    ∃ vx : V,
      x = some vx ∧
      ¬ IsExcVertex (Cone G) cyc H (some vx) ∧
      ((some vx ∈ WPred (Cone G) cyc H ∧
        ((∃ p ∈ Pstar (Cone G) cyc H (some vx),
            ∃ vu : V, some vu ∈ USucc (Cone G) cyc H \ Ustar (Cone G) cyc H (some vx) ∧
              (Cone G).Adj p (some vu) ∧
              (p = none ∨ ∃ vp : V, p = some vp ∧ G.Adj vp vu)) ∨
         (∃ p1 ∈ Pstar (Cone G) cyc H (some vx),
            ∃ p2 ∈ Pstar (Cone G) cyc H (some vx),
              p1 ≠ p2 ∧ (Cone G).Adj p1 p2 ∧
              (p1 = none ∨ p2 = none ∨
                ∃ v1 v2 : V, p1 = some v1 ∧ p2 = some v2 ∧ G.Adj v1 v2)))) ∨
       (some vx ∈ USucc (Cone G) cyc H ∧
        ((∃ q ∈ Pstar (Cone G) (revCyc cyc) H (some vx),
            ∃ vw : V, some vw ∈ WPred (Cone G) cyc H \ Ustar (Cone G) (revCyc cyc) H (some vx) ∧
              (Cone G).Adj q (some vw) ∧
              (q = none ∨ ∃ vq : V, q = some vq ∧ G.Adj vq vw)) ∨
         (∃ q1 ∈ Pstar (Cone G) (revCyc cyc) H (some vx),
            ∃ q2 ∈ Pstar (Cone G) (revCyc cyc) H (some vx),
              q1 ≠ q2 ∧ (Cone G).Adj q1 q2 ∧
              (q1 = none ∨ q2 = none ∨
                ∃ v1 v2 : V, q1 = some v1 ∧ q2 = some v2 ∧ G.Adj v1 v2))))) := by
  have hx_ne : x ≠ none := fun he => by
    rw [he, Finset.mem_union] at hxUW
    rcases hxUW with hU | hW
    · exact hnone_U hU
    · exact hnone_W hW
  obtain ⟨vx, rfl⟩ := eq_some_of_ne_none hx_ne
  refine ⟨vx, rfl, hnotExc, ?_⟩
  rcases hdich with ⟨hxW, hmu | hphi⟩ | ⟨hxU, hmu | hphi⟩
  · refine Or.inl ⟨hxW, Or.inl ?_⟩
    obtain ⟨p, hp, u, hu, hadj⟩ := hmu
    have hu_ne : u ≠ none := fun he => hnone_U (he ▸ (Finset.mem_sdiff.mp hu).1)
    obtain ⟨vu, rfl⟩ := eq_some_of_ne_none hu_ne
    refine ⟨p, hp, vu, hu, hadj, ?_⟩
    cases p with
    | none => exact Or.inl rfl
    | some vp => exact Or.inr ⟨vp, rfl, hadj⟩
  · refine Or.inl ⟨hxW, Or.inr ?_⟩
    obtain ⟨p1, hp1, p2, hp2, hne, hadj⟩ := hphi
    refine ⟨p1, hp1, p2, hp2, hne, hadj, ?_⟩
    cases p1 with
    | none => exact Or.inl rfl
    | some v1 =>
      cases p2 with
      | none => exact Or.inr (Or.inl rfl)
      | some v2 => exact Or.inr (Or.inr ⟨v1, v2, rfl, rfl, hadj⟩)
  · refine Or.inr ⟨hxU, Or.inl ?_⟩
    obtain ⟨q, hq, w, hw, hadj⟩ := hmu
    have hw_ne : w ≠ none := fun he => hnone_W (he ▸ (Finset.mem_sdiff.mp hw).1)
    obtain ⟨vw, rfl⟩ := eq_some_of_ne_none hw_ne
    refine ⟨q, hq, vw, hw, hadj, ?_⟩
    cases q with
    | none => exact Or.inl rfl
    | some vq => exact Or.inr ⟨vq, rfl, hadj⟩
  · refine Or.inr ⟨hxU, Or.inr ?_⟩
    obtain ⟨q1, hq1, q2, hq2, hne, hadj⟩ := hphi
    refine ⟨q1, hq1, q2, hq2, hne, hadj, ?_⟩
    cases q1 with
    | none => exact Or.inl rfl
    | some v1 =>
      cases q2 with
      | none => exact Or.inr (Or.inl rfl)
      | some v2 => exact Or.inr (Or.inr ⟨v1, v2, rfl, rfl, hadj⟩)

end ProofGen.Conjecture199.BJLemmaVConeBranch4
