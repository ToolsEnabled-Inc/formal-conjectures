/-
Copyright 2025 The Formal Conjectures Authors.
Nonnegativity proof: Copyright (c) 2025 Jeremy Tan. Authors: Jeremy Tan, Heather Macbeth.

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

noncomputable def f : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1

/-- The Formal Conjectures nonnegativity proof for the Motzkin polynomial. -/
theorem f_nonneg : ∀ x y : ℝ, 0 ≤ f.eval ![x, y] := by
  intro x y
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, f, Fin.isValue, map_add, map_sub, map_mul, map_pow,
    eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eval_ofNat, map_one]
  by_cases hx : x = 0
  · simp [hx]
  have h : 0 < (x ^ 2 + y ^ 2) ^ 2 := by positivity
  refine nonneg_of_mul_nonneg_left ?_ h
  have H : 0 ≤ (x ^ 3 * y + x * y ^ 3 - 2 * x * y) ^ 2 * (1 + x ^ 2 + y ^ 2)
    + (x ^ 2 - y ^ 2) ^ 2 := by positivity
  linear_combination H

private noncomputable def e (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma eq_e (m : Fin 2 →₀ ℕ) : m = e (m 0) (m 1) := by
  ext i
  fin_cases i
  · simp [e]
  · simp [e]

private lemma e_add (a₁ b₁ a₂ b₂ : ℕ) : e a₁ b₁ + e a₂ b₂ = e (a₁ + a₂) (b₁ + b₂) := by
  ext i
  fin_cases i
  · simp [e]
  · simp [e]

private lemma coeff_f (m : Fin 2 →₀ ℕ) :
    f.coeff m =
      (if m = e 4 2 then 1 else 0) +
      (if m = e 2 4 then 1 else 0) -
      3 * (if m = e 2 2 then 1 else 0) +
      (if m = e 0 0 then 1 else 0) := by
  have h1 : (X 0 : MvPolynomial (Fin 2) ℝ) ^ 4 * X 1 ^ 2 = monomial (e 4 2) 1 := by
    simp only [e, X, monomial_pow, one_pow, monomial_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h2 : (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 4 = monomial (e 2 4) 1 := by
    simp only [e, X, monomial_pow, one_pow, monomial_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h3 : (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 2 = monomial (e 2 2) 1 := by
    simp only [e, X, monomial_pow, one_pow, monomial_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h4 : (1 : MvPolynomial (Fin 2) ℝ) = monomial (e 0 0) 1 := by
    have he0 : e 0 0 = 0 := by simp [e]
    rw [he0]; rfl
  unfold f
  rw [mul_assoc (3 : MvPolynomial (Fin 2) ℝ), h1, h2, h3, h4,
    show (3 : MvPolynomial (Fin 2) ℝ) = C 3 from rfl]
  have hadd : ∀ p q : MvPolynomial (Fin 2) ℝ, (p + q).coeff m = p.coeff m + q.coeff m :=
    fun p q => map_add (MvPolynomial.coeffAddMonoidHom m) p q
  have hsub : ∀ p q : MvPolynomial (Fin 2) ℝ, (p - q).coeff m = p.coeff m - q.coeff m :=
    fun p q => map_sub (MvPolynomial.coeffAddMonoidHom m) p q
  rw [hadd, hsub, hadd, coeff_C_mul, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
  simp only [eq_comm]

private lemma coeff_f_eq_zero_of_ne {m : Fin 2 →₀ ℕ}
    (h1 : m ≠ e 4 2) (h2 : m ≠ e 2 4) (h3 : m ≠ e 2 2) (h4 : m ≠ e 0 0) :
    f.coeff m = 0 := by
  rw [coeff_f, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  ring

private lemma coeff_f_22 : f.coeff (e 2 2) = -3 := by
  have h1 : e 2 2 ≠ e 4 2 := fun h => by have := congrArg (fun g => g 0) h; simp [e] at this
  have h2 : e 2 2 ≠ e 2 4 := fun h => by have := congrArg (fun g => g 1) h; simp [e] at this
  have h4 : e 2 2 ≠ e 0 0 := fun h => by have := congrArg (fun g => g 0) h; simp [e] at this
  rw [coeff_f, if_neg h1, if_neg h2, if_pos rfl, if_neg h4]
  ring

private lemma f_support_mem {m : Fin 2 →₀ ℕ} (hm : f.coeff m ≠ 0) :
    m = e 4 2 ∨ m = e 2 4 ∨ m = e 2 2 ∨ m = e 0 0 := by
  by_contra h
  push_neg at h
  exact hm (coeff_f_eq_zero_of_ne h.1 h.2.1 h.2.2.1 h.2.2.2)

private lemma coeff_sq_eq_sq_of_unique (p : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ)
    (huniq : ∀ u v : Fin 2 →₀ ℕ, u + v = m + m → p.coeff u ≠ 0 → p.coeff v ≠ 0 → u = m ∧ v = m) :
    (p ^ 2).coeff (m + m) = (p.coeff m) ^ 2 := by
  rw [sq, coeff_mul]
  rw [Finset.sum_eq_single (m, m)]
  · ring
  · rintro ⟨u, v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    by_contra hnz
    have hu : p.coeff u ≠ 0 := left_ne_zero_of_mul hnz
    have hv : p.coeff v ≠ 0 := right_ne_zero_of_mul hnz
    obtain ⟨rfl, rfl⟩ := huniq u v huv hu hv
    exact hne rfl
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr rfl)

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
  letI := ord
  letI := hwf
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

theorem f_not_sum_of_squares :
    ¬∃ (n : ℕ) (hn : 0 < n) (S : Fin n → MvPolynomial (Fin 2) ℝ), f = ∑ i, S i ^ 2 := by
  rintro ⟨n, hn, S, hf_eq⟩
  let U : Finset (Fin 2 →₀ ℕ) := Finset.univ.biUnion (fun i => (S i).support)
  have hmemU : ∀ (i : Fin n) (m : Fin 2 →₀ ℕ), (S i).coeff m ≠ 0 → m ∈ U := by
    intro i m hm
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_support_iff.mpr hm⟩
  have hmax_weight (w : (Fin 2 →₀ ℕ) →+ ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ U) :
      ∃ t, w m ≤ w t ∧ f.coeff (t + t) ≠ 0 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨t, _, hmax, _, hpos⟩ := sumSq_max_weight S w ⟨i, hi⟩
    exact ⟨t, hmax i m hi, hf_eq ▸ ne_of_gt hpos⟩
  let coord (j : Fin 2) : (Fin 2 →₀ ℕ) →+ ℤ :=
    { toFun := fun m => (m j : ℤ)
      map_zero' := by simp
      map_add' := by intros; simp }
  have hm_coord (j : Fin 2) (m : Fin 2 →₀ ℕ) (hm : m ∈ U) : m j ≤ 2 := by
    obtain ⟨t, hle, hnz⟩ := hmax_weight (coord j) m hm
    change (m j : ℤ) ≤ (t j : ℤ) at hle
    have h01 : j = 0 ∨ j = 1 := by fin_cases j <;> decide
    rcases h01 with rfl | rfl
    · rcases f_support_mem hnz with h | h | h | h <;>
        (have h0 := congrArg (fun g => g 0) h; simp [e] at h0; omega)
    · rcases f_support_mem hnz with h | h | h | h <;>
        (have h1 := congrArg (fun g => g 1) h; simp [e] at h1; omega)
  have hm0_le2 := hm_coord 0
  have hm1_le2 := hm_coord 1
  have hsum_le3 (m : Fin 2 →₀ ℕ) (hm : m ∈ U) : m 0 + m 1 ≤ 3 := by
    obtain ⟨t, hle, hnz⟩ := hmax_weight (coord 0 + coord 1) m hm
    change (m 0 : ℤ) + m 1 ≤ (t 0 : ℤ) + t 1 at hle
    rcases f_support_mem hnz with h | h | h | h <;>
      (have h0 := congrArg (fun g => g 0) h; have h1 := congrArg (fun g => g 1) h;
       simp [e] at h0 h1; omega)
  have hkill : ∀ (m : Fin 2 →₀ ℕ), f.coeff (m + m) = 0 →
      (∀ u ∈ U, ∀ v ∈ U, u + v = m + m → u = m ∧ v = m) → m ∉ U := by
    intro m hf0 huniq hmU
    have hcoeff : f.coeff (m + m) = ∑ i : Fin n, ((S i).coeff m) ^ 2 := by
      rw [hf_eq, coeff_sum]
      refine Finset.sum_congr rfl fun i _ => coeff_sq_eq_sq_of_unique (S i) m ?_
      intro u v huv hu hv
      exact huniq u (hmemU i u hu) v (hmemU i v hv) huv
    rw [Finset.mem_biUnion] at hmU
    obtain ⟨i₀, _, hi₀⟩ := hmU
    have hpos : 0 < ∑ i : Fin n, ((S i).coeff m) ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (mem_support_iff.mp hi₀)⟩
    linarith
  have h20 : e 2 0 ∉ U := by
    refine hkill (e 2 0) ?_ ?_
    · rw [e_add]; apply coeff_f_eq_zero_of_ne <;> (intro h; have := congrArg (fun g => g 0) h; have := congrArg (fun g => g 1) h; simp [e] at *)
    · intro u hu v hv huv
      have hu0 := hm0_le2 u hu; have hv0 := hm0_le2 v hv
      have h0 := congrArg (fun g => g 0) huv; have h1 := congrArg (fun g => g 1) huv
      simp [e] at h0 h1
      exact ⟨by rw [eq_e u]; congr 1 <;> omega, by rw [eq_e v]; congr 1 <;> omega⟩
  have h02 : e 0 2 ∉ U := by
    refine hkill (e 0 2) ?_ ?_
    · rw [e_add]; apply coeff_f_eq_zero_of_ne <;> (intro h; have := congrArg (fun g => g 0) h; have := congrArg (fun g => g 1) h; simp [e] at *)
    · intro u hu v hv huv
      have hu1 := hm1_le2 u hu; have hv1 := hm1_le2 v hv
      have h0 := congrArg (fun g => g 0) huv; have h1 := congrArg (fun g => g 1) huv
      simp [e] at h0 h1
      exact ⟨by rw [eq_e u]; congr 1 <;> omega, by rw [eq_e v]; congr 1 <;> omega⟩
  have h10 : e 1 0 ∉ U := by
    refine hkill (e 1 0) ?_ ?_
    · rw [e_add]; apply coeff_f_eq_zero_of_ne <;> (intro h; have := congrArg (fun g => g 0) h; have := congrArg (fun g => g 1) h; simp [e] at *)
    · intro u hu v hv huv
      have h0 := congrArg (fun g => g 0) huv; have h1 := congrArg (fun g => g 1) huv
      simp [e] at h0 h1
      have hu_ne2 : u 0 ≠ 2 := fun h => h20 (by rw [eq_e u, h, show u 1 = 0 by omega] at hu; exact hu)
      have hv_ne2 : v 0 ≠ 2 := fun h => h20 (by rw [eq_e v, h, show v 1 = 0 by omega] at hv; exact hv)
      exact ⟨by rw [eq_e u]; congr 1 <;> omega, by rw [eq_e v]; congr 1 <;> omega⟩
  have h01 : e 0 1 ∉ U := by
    refine hkill (e 0 1) ?_ ?_
    · rw [e_add]; apply coeff_f_eq_zero_of_ne <;> (intro h; have := congrArg (fun g => g 0) h; have := congrArg (fun g => g 1) h; simp [e] at *)
    · intro u hu v hv huv
      have h0 := congrArg (fun g => g 0) huv; have h1 := congrArg (fun g => g 1) huv
      simp [e] at h0 h1
      have hu_ne2 : u 1 ≠ 2 := fun h => h02 (by rw [eq_e u, h, show u 0 = 0 by omega] at hu; exact hu)
      have hv_ne2 : v 1 ≠ 2 := fun h => h02 (by rw [eq_e v, h, show v 0 = 0 by omega] at hv; exact hv)
      exact ⟨by rw [eq_e u]; congr 1 <;> omega, by rw [eq_e v]; congr 1 <;> omega⟩
  have h22_eq : f.coeff (e 2 2) = ∑ i : Fin n, ((S i).coeff (e 1 1)) ^ 2 := by
    have he22 : e 1 1 + e 1 1 = e 2 2 := by rw [e_add]
    rw [← he22, hf_eq, coeff_sum]
    refine Finset.sum_congr rfl fun i _ => coeff_sq_eq_sq_of_unique (S i) (e 1 1) ?_
    intro u v huv hu hv
    have huU := hmemU i u hu
    have hvU := hmemU i v hv
    have hus := hsum_le3 u huU
    have hvs := hsum_le3 v hvU
    have h0 := congrArg (fun g => g 0) huv; have h1 := congrArg (fun g => g 1) huv
    simp [e] at h0 h1
    have hu_n10 : ¬(u 0 = 1 ∧ u 1 = 0) := fun ⟨a, b⟩ => h10 (by rw [eq_e u, a, b] at huU; exact huU)
    have hu_n01 : ¬(u 0 = 0 ∧ u 1 = 1) := fun ⟨a, b⟩ => h01 (by rw [eq_e u, a, b] at huU; exact huU)
    have hu_n20 : ¬(u 0 = 2 ∧ u 1 = 0) := fun ⟨a, b⟩ => h20 (by rw [eq_e u, a, b] at huU; exact huU)
    have hu_n02 : ¬(u 0 = 0 ∧ u 1 = 2) := fun ⟨a, b⟩ => h02 (by rw [eq_e u, a, b] at huU; exact huU)
    have hv_n10 : ¬(v 0 = 1 ∧ v 1 = 0) := fun ⟨a, b⟩ => h10 (by rw [eq_e v, a, b] at hvU; exact hvU)
    have hv_n01 : ¬(v 0 = 0 ∧ v 1 = 1) := fun ⟨a, b⟩ => h01 (by rw [eq_e v, a, b] at hvU; exact hvU)
    have hv_n20 : ¬(v 0 = 2 ∧ v 1 = 0) := fun ⟨a, b⟩ => h20 (by rw [eq_e v, a, b] at hvU; exact hvU)
    have hv_n02 : ¬(v 0 = 0 ∧ v 1 = 2) := fun ⟨a, b⟩ => h02 (by rw [eq_e v, a, b] at hvU; exact hvU)
    exact ⟨by rw [eq_e u]; congr 1 <;> omega, by rw [eq_e v]; congr 1 <;> omega⟩
  have hnonneg : 0 ≤ ∑ i : Fin n, ((S i).coeff (e 1 1)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [coeff_f_22] at h22_eq
  linarith

end Hilbert17
