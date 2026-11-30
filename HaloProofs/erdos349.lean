import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image

namespace Erdos349

theorem exists_finsetSum_two_pow (k : ℕ) :
    ∃ E : Finset ℕ, k = ∑ i ∈ E, 2 ^ i := by
  refine Nat.strongRecOn k fun k ih => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨∅, rfl⟩
  · have hlt : k / 2 < k := Nat.div_lt_self hk (by decide)
    obtain ⟨E, hE⟩ := ih (k / 2) hlt
    let E' : Finset ℕ := E.image (· + 1)
    have hsum : ∑ i ∈ E', 2 ^ i = 2 * (k / 2) := by
      rw [Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
      have hpow : ∑ i ∈ E, 2 ^ (i + 1) = ∑ i ∈ E, 2 * 2 ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ']
      rw [hpow, ← Finset.mul_sum, ← hE]
    have h0 : (0 : ℕ) ∉ E' := by
      simp only [E', Finset.mem_image]
      rintro ⟨i, _, hi⟩
      exact Nat.succ_ne_zero i hi
    rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
    · refine ⟨E', ?_⟩
      rw [hsum]
      omega
    · refine ⟨insert 0 E', ?_⟩
      rw [Finset.sum_insert h0, hsum]
      omega

end Erdos349
