/-
Copyright 2025 The Formal Conjectures Authors.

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

public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

/-!
# The Motzkin polynomial is nonnegative and is not a sum of polynomial squares

The bivariate Motzkin polynomial takes nonnegative real values everywhere and cannot be written as a finite sum of squares of real polynomials.
-/

@[expose] public section

open Real MvPolynomial

namespace Hilbert17

/-- The bivariate Motzkin polynomial with real coefficients. -/
noncomputable def f : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1

/-- The Motzkin polynomial takes nonnegative values at every real point. -/
theorem f_nonneg : ∀ x y : ℝ, 0 ≤ f.eval ![x, y] := by sorry

/-- For any additive integer weight, some exponent of maximum weight among the
summands survives doubling in their sum of squares. Its coefficient is the sum of
the squares of the original coefficients, and is strictly positive. -/
theorem sumSq_max_weight {σ ι R : Type*} [Fintype ι]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (S : ι → MvPolynomial σ R) (w : (σ →₀ ℕ) →+ ℤ)
    {m : σ →₀ ℕ} (hm : ∃ i, m ∈ (S i).support) :
    ∃ t : σ →₀ ℕ, (∃ i, t ∈ (S i).support) ∧
      (∀ i, ∀ u ∈ (S i).support, w u ≤ w t) ∧
      (∑ i, S i ^ 2).coeff (t + t) = ∑ i, ((S i).coeff t) ^ 2 ∧
      0 < (∑ i, S i ^ 2).coeff (t + t) := by sorry

/-- No nonempty finite family of real polynomials has sum of squares equal to the Motzkin polynomial. -/
theorem f_not_sum_of_squares :
    ¬∃ (n : ℕ) (hn : 0 < n) (S : Fin n → MvPolynomial (Fin 2) ℝ), f = ∑ i, S i ^ 2 := by sorry

end Hilbert17
