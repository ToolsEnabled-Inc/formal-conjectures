import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos311

open Finset

noncomputable def delta (N : ℕ) : ℝ :=
  sInf {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|}

theorem delta_ge_inv_lcm (N : ℕ) : 1 / (((Icc 1 N).lcm id : ℕ) : ℝ) ≤ delta N := by
  set L : ℕ := (Icc 1 N).lcm id
  have hL_pos : 0 < L := by
    have hne : L ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨n, hn, hn0⟩ := h0
      rw [Finset.mem_Icc] at hn
      simp only [id_eq] at hn0
      omega
    omega
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  unfold delta
  refine le_csInf ?_ ?_
  · exact ⟨1, one_ne_zero, ∅, empty_subset _, by simp⟩
  · rintro x ⟨hx_ne, A, hA, rfl⟩
    have hmul : (L : ℝ) * (1 - ∑ n ∈ A, (1 : ℝ) / n) = ((L : ℤ) - ∑ n ∈ A, ((L / n : ℕ) : ℤ) : ℤ) := by
      rw [mul_sub, mul_one, Finset.mul_sum]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnIcc : n ∈ Icc 1 N := hA hn
      have hdvd : n ∣ L := Finset.dvd_lcm hnIcc
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hnIcc).1
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn_pos)
      have hdiv : ((L / n : ℕ) : ℝ) * (n : ℝ) = (L : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [mul_one_div, div_eq_iff hn_ne]
      exact hdiv.symm
    set z : ℤ := (L : ℤ) - ∑ n ∈ A, ((L / n : ℕ) : ℤ)
    have hz_ne : z ≠ 0 := by
      intro hz0
      have h0 : (L : ℝ) * (1 - ∑ n ∈ A, (1 : ℝ) / n) = 0 := by rw [hmul, hz0]; simp
      have h1 : 1 - ∑ n ∈ A, (1 : ℝ) / n = 0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hL_real_pos)
      exact hx_ne (by rw [h1, abs_zero])
    have habs_z : (1 : ℝ) ≤ |(z : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
      exact_mod_cast h1
    have hLx : (1 : ℝ) ≤ (L : ℝ) * |1 - ∑ n ∈ A, (1 : ℝ) / n| := by
      rw [← abs_of_pos hL_real_pos, ← abs_mul, hmul]
      exact habs_z
    rw [one_div]
    exact (inv_le_iff_one_le_mul₀ hL_real_pos).mpr (by rw [mul_comm]; exact hLx)

end Erdos311
