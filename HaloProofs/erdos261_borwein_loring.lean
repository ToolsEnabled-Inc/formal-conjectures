import Mathlib.Data.Rat.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Erdos261

private lemma sum_Ioc_div_two_pow (n m : ℕ) :
    ∑ k ∈ Finset.Ioc n (n + m), (k : ℚ) / (2 ^ k : ℚ) =
      ((n + 2 : ℚ) - ((n + m + 2 : ℚ) / (2 ^ m : ℚ))) / (2 ^ n : ℚ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hIoc : Finset.Ioc n (n + (m + 1)) = insert (n + m + 1) (Finset.Ioc n (n + m)) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : n + m + 1 ∉ Finset.Ioc n (n + m) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hIoc, Finset.sum_insert hnotmem, ih]
    push_cast
    have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by decide)
    have h2m : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by decide)
    rw [pow_succ, pow_add, pow_add, pow_one]
    field_simp
    ring

theorem erdos_261.variants.borwein_loring (m : ℕ) (hm : 0 < m) :
    let n := 2 ^ (m + 1) - m - 2
    n / (2 ^ n : ℚ) = ∑ k ∈ Finset.Ioc n (n + m), k / (2 ^ k : ℚ) := by
  intro n
  have hge : m + 2 ≤ 2 ^ (m + 1) := by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · decide
      · have h1 := ih hk
        have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
        omega
  have hn_add : n + m + 2 = 2 ^ (m + 1) := by
    dsimp only [n]
    omega
  rw [sum_Ioc_div_two_pow n m]
  have hcast : (n + m + 2 : ℚ) = (2 ^ (m + 1) : ℚ) := by
    exact_mod_cast hn_add
  rw [hcast, pow_succ]
  have h2m : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by decide)
  field_simp
  ring

end Erdos261
