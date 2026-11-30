import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Erdos261

def Erdos261Prop (n : ℕ) : Prop := ∃ᵉ (t ≥ 2) (a : Fin t → ℕ), a.Injective ∧
  (1 ≤ a) ∧ n / (2 ^ n : ℚ) = ∑ k, (a k) / (2 ^ (a k) : ℚ)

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

private lemma borwein_loring_prop (m : ℕ) (hm : 2 ≤ m) :
    Erdos261Prop (2 ^ (m + 1) - m - 2) := by
  set n := 2 ^ (m + 1) - m - 2
  refine ⟨m, hm, fun i : Fin m => n + i.1 + 1, fun i j hij => by dsimp only at hij; exact Fin.ext (by omega), fun i => by change 1 ≤ n + i.1 + 1; omega, ?_⟩
  have hge : m + 2 ≤ 2 ^ (m + 1) := by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases le_or_gt 2 k with hk | hk
      · have h1 := ih hk
        have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
        omega
      · have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl <;> decide
  have hn_add : n + m + 2 = 2 ^ (m + 1) := by omega
  have hbl : (n : ℚ) / (2 ^ n : ℚ) = ∑ k ∈ Finset.Ioc n (n + m), (k : ℚ) / (2 ^ k : ℚ) := by
    rw [sum_Ioc_div_two_pow n m]
    have hcast : (n + m + 2 : ℚ) = (2 ^ (m + 1) : ℚ) := by exact_mod_cast hn_add
    rw [hcast, pow_succ]
    have h2m : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by decide)
    field_simp
    ring
  rw [hbl]
  refine (Finset.sum_nbij (fun i : Fin m => n + i.1 + 1) ?_ ?_ ?_ ?_).symm
  · intro i _; simp only [Finset.mem_Ioc]; omega
  · intro i _ j _ hij; dsimp only at hij; exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Ioc] at hk
    exact ⟨⟨k - n - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
  · intro i _; rfl

private lemma two_pow_sub_strictMono : StrictMono (fun k : ℕ => 2 ^ (k + 3) - (k + 2) - 2) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hge : k + 5 ≤ 2 ^ (k + 3) := by
    induction k with
    | zero => decide
    | succ j ih =>
      have h2 : 2 ^ (j + 1 + 3) = 2 * 2 ^ (j + 3) := by rw [pow_succ']
      omega
  have h2 : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by rw [pow_succ']
  omega

theorem erdos_261.parts.i : {n : ℕ | 0 < n ∧ Erdos261Prop n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem two_pow_sub_strictMono.injective fun k => ?_
  have hge : k + 5 ≤ 2 ^ (k + 3) := by
    induction k with
    | zero => decide
    | succ j ih =>
      have h2 : 2 ^ (j + 1 + 3) = 2 * 2 ^ (j + 3) := by rw [pow_succ']
      omega
  refine ⟨by omega, ?_⟩
  have h := borwein_loring_prop (k + 2) (by omega)
  simpa only [show k + 2 + 1 = k + 3 by omega] using h

end Erdos261
