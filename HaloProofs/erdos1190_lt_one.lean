import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos1190

theorem erdos_1190.variants.lt_one (m : ℕ) (hm : 1 ≤ m) (S : Finset ℕ) (a : ℕ → ℤ)
    (hS : ∀ n ∈ S, m < n)
    (hdisj : ∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) :
    (∑ n ∈ S, (n : ℝ)⁻¹) < 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  have hge2 : ∀ n ∈ S, 2 ≤ n := fun n hn => by have := hS n hn; omega
  have hpos : ∀ n ∈ S, 0 < n := fun n hn => by have := hge2 n hn; omega
  let M : ℕ := S.lcm id
  have hdvd : ∀ n ∈ S, n ∣ M := fun n hn => Finset.dvd_lcm hn
  have hM_pos : 0 < M := by
    obtain ⟨n0, hn0⟩ := hSne
    have hne : M ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨n, hn, hn0'⟩ := h0
      have := hpos n hn
      simp only [id_eq] at hn0'
      omega
    omega
  -- For each n ∈ S, define residue class C n ⊆ Finset.range M of size M / n
  let r : ℕ → ℕ := fun n => (a n % (n : ℤ)).toNat
  have hr_lt : ∀ n ∈ S, r n < n := by
    intro n hn
    have hnp : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (hpos n hn)
    have h0 : 0 ≤ a n % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hnp)
    have hlt : a n % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hnp
    have hcast : ((r n : ℕ) : ℤ) = a n % (n : ℤ) := Int.toNat_of_nonneg h0
    omega
  have hr_mod : ∀ n ∈ S, ((r n : ℕ) : ℤ) ≡ a n [ZMOD n] := by
    intro n hn
    have hnp : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (hpos n hn)
    have h0 : 0 ≤ a n % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hnp)
    have hcast : ((r n : ℕ) : ℤ) = a n % (n : ℤ) := Int.toNat_of_nonneg h0
    rw [Int.ModEq, hcast, Int.emod_emod]
  let C : ℕ → Finset ℕ := fun n => (Finset.range (M / n)).image (fun k => r n + k * n)
  have hC_sub : ∀ n ∈ S, C n ⊆ Finset.range M := by
    intro n hn x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Finset.mem_range] at hk ⊢
    have hlt := hr_lt n hn
    have hmul : (k + 1) * n ≤ (M / n) * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hk)
    rw [Nat.div_mul_cancel (hdvd n hn)] at hmul
    rw [add_mul, one_mul] at hmul
    omega
  have hC_card : ∀ n ∈ S, (C n).card = M / n := by
    intro n hn
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro k1 k2 h
      have hmul : k1 * n = k2 * n := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_right (hpos n hn) hmul
  have hC_mod : ∀ n ∈ S, ∀ x ∈ C n, (x : ℤ) ≡ a n [ZMOD n] := by
    intro n hn x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    have hrm := hr_mod n hn
    have h1 : (((r n + k * n : ℕ) : ℤ)) ≡ ((r n : ℕ) : ℤ) [ZMOD n] := by
      push_cast
      rw [Int.ModEq, Int.add_mul_emod_self_right]
    exact h1.trans hrm
  have hC_disj : Set.PairwiseDisjoint (S : Set ℕ) C := by
    intro n hn n' hn' hne
    change Disjoint (C n) (C n')
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hdisj n hn n' hn' hne ⟨(x : ℤ), hC_mod n hn x hx, hC_mod n' hn' x hx'⟩
  -- Step 1: ∑ (M / n) ≤ M, hence ∑ (n : ℝ)⁻¹ ≤ 1
  have hU_sub : S.biUnion C ⊆ Finset.range M := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨n, hn, hxn⟩ := hx
    exact hC_sub n hn hxn
  have hU_card : (S.biUnion C).card = ∑ n ∈ S, M / n := by
    rw [Finset.card_biUnion hC_disj]
    exact Finset.sum_congr rfl hC_card
  have hsum_le_M : ∑ n ∈ S, M / n ≤ M := by
    rw [← hU_card]
    have hle := Finset.card_le_card hU_sub
    rwa [Finset.card_range] at hle
  -- Step 2: Strict inequality via Mirsky-Newman root of unity!
  have hsum_lt_M : ∑ n ∈ S, M / n < M := by
    by_contra hge
    have hsum_eq_M : ∑ n ∈ S, M / n = M := le_antisymm hsum_le_M (not_lt.mp hge)
    have hU_eq : S.biUnion C = Finset.range M := by
      refine Finset.eq_of_subset_of_card_le hU_sub ?_
      rw [Finset.card_range, hU_card, hsum_eq_M]
    let N : ℕ := S.max' hSne
    have hN_mem : N ∈ S := Finset.max'_mem S hSne
    have hN_ge2 : 2 ≤ N := hge2 N hN_mem
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    have hζ_pow : ∀ k : ℕ, ζ ^ k = Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ))) := by
      intro k
      rw [← Complex.exp_nat_mul]
    have hζ_N : ζ ^ N = 1 := by
      rw [hζ_pow N]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I :=
        mul_div_cancel₀ _ hN_ne
      rw [hmul]
      exact Complex.exp_two_pi_mul_I
    have hζ_M : ζ ^ M = 1 := by
      obtain ⟨q, hq⟩ := hdvd N hN_mem
      rw [hq, pow_mul, hζ_N, one_pow]
    have hζ_ne_one : ∀ k : ℕ, 0 < k → k < N → ζ ^ k ≠ 1 := by
      intro k hk_pos hk_lt heq
      rw [hζ_pow k, Complex.exp_eq_one_iff] at heq
      obtain ⟨t, ht⟩ := heq
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : (k : ℂ) / (N : ℂ) = (t : ℂ) := by
        have h1 : ((k : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) = (t : ℂ) * (2 * Real.pi * Complex.I) := by
          calc
            ((k : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I)
                = (k : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) := by ring
            _ = (t : ℂ) * (2 * Real.pi * Complex.I) := ht
        exact mul_right_cancel₀ h2piI h1
      have hmul : (k : ℂ) = (t : ℂ) * (N : ℂ) := (div_eq_iff hN_ne).mp hdiv
      have hmulZ : (k : ℤ) = t * (N : ℤ) := by
        exact_mod_cast hmul
      have hle_t : (1 : ℤ) ≤ t := by
        by_contra hle0
        have ht0 : t ≤ 0 := by omega
        have hprod : t * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht0 (by positivity)
        omega
      have hgeN : (N : ℤ) ≤ t * (N : ℤ) := by
        calc
          (N : ℤ) = 1 * (N : ℤ) := (one_mul _).symm
          _ ≤ t * (N : ℤ) := mul_le_mul_of_nonneg_right hle_t (by positivity)
      omega
    -- Left side: ∑_{x < M} ζ^x = 0
    have hLHS : ∑ x ∈ Finset.range M, ζ ^ x = 0 := by
      have hmul := geom_sum_mul ζ M
      rw [hζ_M, sub_self] at hmul
      have hsub_ne : ζ - 1 ≠ 0 := by
        rw [sub_ne_zero]
        have := hζ_ne_one 1 (by decide) (by omega)
        rwa [pow_one] at this
      exact (mul_eq_zero.mp hmul).resolve_right hsub_ne
    -- Right side: ∑_{n ∈ S} ∑_{x ∈ C n} ζ^x = ζ^(r N) * (M / N)
    have hC_sum : ∀ n ∈ S, ∑ x ∈ C n, ζ ^ x = if n = N then ζ ^ (r N) * ((M / N : ℕ) : ℂ) else 0 := by
      intro n hn
      rw [Finset.sum_image]
      · have hfact : ∑ k ∈ Finset.range (M / n), ζ ^ (r n + k * n) =
            ζ ^ (r n) * ∑ k ∈ Finset.range (M / n), (ζ ^ n) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add, mul_comm k n, pow_mul]
        rw [hfact]
        split_ifs with hEq
        · subst hEq
          simp only [hζ_N, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        · have hn_lt : n < N := lt_of_le_of_ne (Finset.le_max' S n hn) hEq
          have hzn_ne : ζ ^ n - 1 ≠ 0 := sub_ne_zero.mpr (hζ_ne_one n (hpos n hn) hn_lt)
          have hgeom := geom_sum_mul (ζ ^ n) (M / n)
          have hpowM : (ζ ^ n) ^ (M / n) = 1 := by
            rw [← pow_mul, Nat.mul_div_cancel' (hdvd n hn), hζ_M]
          rw [hpowM, sub_self] at hgeom
          have h0 : ∑ k ∈ Finset.range (M / n), (ζ ^ n) ^ k = 0 :=
            (mul_eq_zero.mp hgeom).resolve_right hzn_ne
          rw [h0, mul_zero]
      · intro k1 _ k2 _ h
        exact Nat.eq_of_mul_eq_mul_right (hpos n hn) (Nat.add_left_cancel h)
    have hRHS : ∑ x ∈ Finset.range M, ζ ^ x = ζ ^ (r N) * ((M / N : ℕ) : ℂ) := by
      rw [← hU_eq, Finset.sum_biUnion hC_disj]
      rw [Finset.sum_congr rfl hC_sum]
      simp [hN_mem]
    rw [hLHS] at hRHS
    have hζr_ne : ζ ^ (r N) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hq_pos : 0 < M / N := Nat.div_pos (Nat.le_of_dvd hM_pos (hdvd N hN_mem)) (by omega)
    have hq_ne : ((M / N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hζr_ne hq_ne hRHS.symm
  -- Step 3: Convert ∑ (M / n) < M into (∑ n ∈ S, (n : ℝ)⁻¹) < 1
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hmul_sum : (M : ℝ) * (∑ n ∈ S, (n : ℝ)⁻¹) = ∑ n ∈ S, ((M / n : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hpos n hn))
    have hdiv_cast : ((M / n : ℕ) : ℝ) * (n : ℝ) = (M : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd n hn)
    calc
      (M : ℝ) * (n : ℝ)⁻¹ = (((M / n : ℕ) : ℝ) * (n : ℝ)) * (n : ℝ)⁻¹ := by rw [hdiv_cast]
      _ = ((M / n : ℕ) : ℝ) * ((n : ℝ) * (n : ℝ)⁻¹) := by ring
      _ = ((M / n : ℕ) : ℝ) := by rw [mul_inv_cancel₀ hn_ne, mul_one]
  have hlt_real : (∑ n ∈ S, ((M / n : ℕ) : ℝ)) < (M : ℝ) := by
    exact_mod_cast hsum_lt_M
  rw [← hmul_sum] at hlt_real
  nlinarith

end Erdos1190
