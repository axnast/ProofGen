/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

set_option linter.style.header false

/-!
# OEIS A006165 and Peter Bala's Conjectures (i)–(vi): Definitions

The sequence `a : ℕ → ℕ` (OEIS A006165) is given by `a(1) = a(2) = 1` and,
for `n ≥ 3`, `a(n) = a(⌊n/2⌋) + a(⌈n/2⌉)`; we set `a(0) = 1` so that `a` is
total and positive on all of `ℕ`. The `k`-th iterate is `aIter k n`, so
`aIter 1 n = a n`, `aIter 2 n = a (a n)`, etc.

Peter Bala's six conjectures (July 31, 2022) are stated verbatim below for
every integer `n ≥ 2` (and `k ≥ 2` in conjecture (vi)).
-/

@[expose] public section

namespace ProofGen.A006165

/-- OEIS A006165: `a(0) = a(1) = a(2) = 1`, and
`a(n) = a(n / 2) + a((n + 1) / 2)` for `n ≥ 3`. -/
def a (n : ℕ) : ℕ :=
  if n ≤ 2 then 1 else a (n / 2) + a ((n + 1) / 2)
termination_by n
decreasing_by
  · exact Nat.div_lt_self (by omega) (by decide : 1 < 2)
  · apply Nat.div_lt_of_lt_mul
    omega

lemma a_of_le_two (n : ℕ) (h : n ≤ 2) : a n = 1 := by
  unfold a
  simp [h]

lemma a_eq_halves (n : ℕ) (h : 3 ≤ n) : a n = a (n / 2) + a ((n + 1) / 2) := by
  rw [a]
  simp [show ¬ n ≤ 2 by omega]

@[simp] lemma a_zero : a 0 = 1 := a_of_le_two 0 (by omega)
@[simp] lemma a_one : a 1 = 1 := a_of_le_two 1 (by omega)
@[simp] lemma a_two : a 2 = 1 := a_of_le_two 2 (by omega)

@[simp] lemma a_three : a 3 = 2 := by
  rw [a_eq_halves 3 (by omega)]
  norm_num

@[simp] lemma a_four : a 4 = 2 := by
  rw [a_eq_halves 4 (by omega)]
  norm_num

lemma a_even (r : ℕ) (hr : 2 ≤ r) : a (2 * r) = 2 * a r := by
  rw [a_eq_halves (2 * r) (by omega)]
  have h1 : (2 * r) / 2 = r := Nat.mul_div_right r (by decide : 0 < 2)
  have h2 : (2 * r + 1) / 2 = r := by omega
  rw [h1, h2]
  omega

lemma a_odd (r : ℕ) (hr : 1 ≤ r) : a (2 * r + 1) = a r + a (r + 1) := by
  rw [a_eq_halves (2 * r + 1) (by omega)]
  have h1 : (2 * r + 1) / 2 = r := by omega
  have h2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  rw [h1, h2]

/-- The `k`-th iterate of `a`, with `aIter 0 n = n` and `aIter (k+1) n = a (aIter k n)`. -/
def aIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => a (aIter k n)

@[simp] lemma aIter_zero (n : ℕ) : aIter 0 n = n := rfl
@[simp] lemma aIter_succ (k n : ℕ) : aIter (k + 1) n = a (aIter k n) := rfl
@[simp] lemma aIter_one (n : ℕ) : aIter 1 n = a n := rfl

lemma aIter_add (k l n : ℕ) : aIter (k + l) n = aIter k (aIter l n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [show k + 1 + l = (k + l) + 1 by omega, aIter_succ, ih]
      rfl

lemma aIter_succ_last (k n : ℕ) : aIter (k + 1) n = aIter k (a n) := by
  calc
    aIter (k + 1) n = aIter k (aIter 1 n) := aIter_add k 1 n
    _ = aIter k (a n) := by rw [aIter_one]

/-! ### Verbatim statements of Peter Bala's six conjectures on OEIS A006165 -/

/-- Conjecture (i): `a(n) + a(n - a(n - a(n - a(n - a(n))))) = n`. -/
def ConjI (n : ℕ) : Prop :=
  a n + a (n - a (n - a (n - a (n - a n)))) = n

/-- Conjecture (ii):
`a(n - a(n - a(n - a(n)))) = a(n - a(n - a(n - a(n - a(n - a(n))))))`. -/
def ConjII (n : ℕ) : Prop :=
  a (n - a (n - a (n - a n))) =
    a (n - a (n - a (n - a (n - a (n - a n)))))

/-- Conjecture (iii): `a^{(2)}(n) = a(n - a(n - a(n - a(n))))`. -/
def ConjIII (n : ℕ) : Prop :=
  aIter 2 n = a (n - a (n - a (n - a n)))

/-- Conjecture (iv): `n - a(n) = a(n - a^{(2)}(n))`. -/
def ConjIV (n : ℕ) : Prop :=
  n - a n = a (n - aIter 2 n)

/-- Conjecture (v):
`a(n - a(n)) = a^{(2)}(n - a^{(2)}(n - a^{(2)}(n - a^{(2)}(n))))`. -/
def ConjV (n : ℕ) : Prop :=
  a (n - a n) =
    aIter 2 (n - aIter 2 (n - aIter 2 (n - aIter 2 n)))

/-- Conjecture (vi): for `k ≥ 2`,
`a^{(k)}(n - a^{(k)}(n)) =
 a^{(k)}(n - a^{(k)}(n - a^{(k)}(n - a^{(k)}(n))))`. -/
def ConjVI (k n : ℕ) : Prop :=
  aIter k (n - aIter k n) =
    aIter k (n - aIter k (n - aIter k (n - aIter k n)))

end ProofGen.A006165
