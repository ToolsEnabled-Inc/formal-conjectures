/-
Copyright (c) 2026 Joshua Pinckard and TESI with HALO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Extremal coefficients in a finite sum of polynomial squares

The integer-weight argument extends the support obstruction in TESI with HALO's
Motzkin proof. The lexicographic tie-break builds on viniciusdepadua's earlier
bivariate proof in Formal Conjectures PR #8332.
-/

open MvPolynomial

namespace Hilbert17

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
      0 < (∑ i, S i ^ 2).coeff (t + t) := by
  classical
  obtain ⟨ord, hwf⟩ := exists_wellFoundedGT σ
  let := ord
  let := hwf
  let tie := (MonomialOrder.lex (σ := σ)).toSyn
  let U := Finset.univ.biUnion (fun i => (S i).support)
  have memU {v : σ →₀ ℕ} : v ∈ U ↔ ∃ i, v ∈ (S i).support := by simp [U]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image U w ⟨m, memU.mpr hm⟩
  let top := U.filter fun u => w u = w a
  have htop : a ∈ top := Finset.mem_filter.mpr ⟨ha, rfl⟩
  obtain ⟨t, ht, hlast⟩ := Finset.exists_max_image top tie ⟨a, htop⟩
  obtain ⟨htU, hwt⟩ := Finset.mem_filter.mp ht
  have hcoeff : (∑ i, S i ^ 2).coeff (t + t) = ∑ i, ((S i).coeff t) ^ 2 := by
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, coeff_mul, Finset.sum_eq_single (t, t)]
    · ring
    · rintro ⟨u, v⟩ huv hne
      rw [Finset.mem_antidiagonal] at huv
      by_contra hnz
      have hu := memU.mpr ⟨i, mem_support_iff.mpr (left_ne_zero_of_mul hnz)⟩
      have hv := memU.mpr ⟨i, mem_support_iff.mpr (right_ne_zero_of_mul hnz)⟩
      have hsum : w u + w v = w t + w t := by rw [← map_add, huv, map_add]
      have h1 := hmax u hu
      have h2 := hmax v hv
      have hu' := hlast u (Finset.mem_filter.mpr ⟨hu, by omega⟩)
      have hv' := hlast v (Finset.mem_filter.mpr ⟨hv, by omega⟩)
      have hs : tie u + tie v = tie t + tie t := by rw [← map_add, huv, map_add]
      have heq : tie u = tie t := by
        apply le_antisymm hu'
        by_contra! h
        exact (add_lt_add_of_lt_of_le h hv').ne hs
      have heq' : tie v = tie t := add_left_cancel (heq ▸ hs)
      exact hne (Prod.ext (tie.injective heq) (tie.injective heq'))
    · intro hh
      exact (hh (Finset.mem_antidiagonal.mpr rfl)).elim
  refine ⟨t, memU.mp htU, fun i u hu => hwt ▸ hmax u (memU.mpr ⟨i, hu⟩), hcoeff, ?_⟩
  rw [hcoeff]
  obtain ⟨i, hi⟩ := memU.mp htU
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (mem_support_iff.mp hi)⟩

end Hilbert17
