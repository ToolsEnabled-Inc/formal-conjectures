import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace EswarathasanLevineConjecture

def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

private lemma harmonic_eq_sum_Icc (n : ℕ) :
    harmonic n = ∑ j ∈ Finset.Icc 1 n, (j : ℚ)⁻¹ := by
  induction n with
  | zero =>
    simp [harmonic_zero]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [harmonic_succ, ih, hIcc, Finset.sum_insert hnotmem, add_comm]

theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = ∅ := by
  ext n
  simp only [harmonicNumDivisibleSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hn hdvd
  set k := Nat.log 2 n
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  let oddPart : ℕ → ℕ := fun j => j / 2 ^ (j.factorization 2)
  set oddProd : ℕ := ∏ j ∈ Finset.Icc 1 n, oddPart j
  set B : ℕ := 2 ^ k * oddProd
  have hodd_part : ∀ j ∈ Finset.Icc 1 n, Odd (oddPart j) := by
    intro j hj
    have hj0 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
    have hpow_dvd : 2 ^ (j.factorization 2) ∣ j := Nat.ordProj_dvd j 2
    have hj_eq : 2 ^ (j.factorization 2) * oddPart j = j := Nat.mul_div_cancel' hpow_dvd
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    obtain ⟨m, hm⟩ := h2
    have hpow_succ : 2 ^ (j.factorization 2 + 1) ∣ j := by
      refine ⟨m, ?_⟩
      calc j = 2 ^ (j.factorization 2) * oddPart j := hj_eq.symm
        _ = 2 ^ (j.factorization 2) * (2 * m) := by rw [hm]
        _ = 2 ^ (j.factorization 2 + 1) * m := by rw [pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hj0).mp hpow_succ
    omega
  have hodd_prod : Odd oddProd := by
    have hgen : ∀ s : Finset ℕ, (∀ j ∈ s, Odd (oddPart j)) → Odd (∏ j ∈ s, oddPart j) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp [odd_one]
      | cons a s ha ih =>
        intro hs
        rw [Finset.prod_cons]
        exact (hs a (Finset.mem_cons_self a s)).mul
          (ih fun j hj => hs j (Finset.mem_cons_of_mem hj))
    exact hgen (Finset.Icc 1 n) hodd_part
  have hfac_le : ∀ j ∈ Finset.Icc 1 n, j.factorization 2 ≤ k := by
    intro j hj
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hpow_le : 2 ^ (j.factorization 2) ≤ j := Nat.le_of_dvd hj_pos (Nat.ordProj_dvd j 2)
    have hlt : 2 ^ (j.factorization 2) < 2 ^ (k + 1) := lt_of_le_of_lt (le_trans hpow_le hj_le) hn_lt
    have hlt_exp : j.factorization 2 < k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have hfac_lt : ∀ j ∈ Finset.Icc 1 n, j ≠ 2 ^ k → j.factorization 2 < k := by
    intro j hj hj_ne
    have hle := hfac_le j hj
    by_contra hnotlt
    have heq : j.factorization 2 = k := by omega
    have h2k_dvd : 2 ^ k ∣ j := heq ▸ Nat.ordProj_dvd j 2
    obtain ⟨m, hm⟩ := h2k_dvd
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt2
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl
      · omega
      · exact hj_ne (by simpa using hm)
    have hge : 2 ^ (k + 1) ≤ j := by
      rw [hm, pow_succ]
      exact Nat.mul_le_mul_left (2 ^ k) hm_ge2
    omega
  have hj_dvd_B : ∀ j ∈ Finset.Icc 1 n, j ∣ B := by
    intro j hj
    have hj_eq : 2 ^ (j.factorization 2) * oddPart j = j := Nat.mul_div_cancel' (Nat.ordProj_dvd j 2)
    rw [← hj_eq]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (hfac_le j hj)) (Finset.dvd_prod_of_mem oddPart hj)
  have h2_dvd_div : ∀ j ∈ Finset.Icc 1 n, j ≠ 2 ^ k → 2 ∣ B / j := by
    intro j hj hj_ne
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    have hj_eq : 2 ^ (j.factorization 2) * oddPart j = j := Nat.mul_div_cancel' (Nat.ordProj_dvd j 2)
    have h2j_dvd : 2 * j ∣ B := by
      have hlt := hfac_lt j hj hj_ne
      have hpow_dvd : 2 ^ (j.factorization 2 + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      have h2j_eq : 2 * j = 2 ^ (j.factorization 2 + 1) * oddPart j := by
        calc 2 * j = 2 * (2 ^ (j.factorization 2) * oddPart j) := by rw [hj_eq]
          _ = 2 ^ (j.factorization 2 + 1) * oddPart j := by rw [pow_succ]; ring
      rw [h2j_eq]
      exact Nat.mul_dvd_mul hpow_dvd (Finset.dvd_prod_of_mem oddPart hj)
    obtain ⟨q, hq⟩ := h2j_dvd
    refine ⟨q, ?_⟩
    have hmul : B / j * j = 2 * q * j := by
      rw [Nat.div_mul_cancel (hj_dvd_B j hj), hq]
      ring
    exact Nat.eq_of_mul_eq_mul_right hj_pos hmul
  set S : ℕ := ∑ j ∈ Finset.Icc 1 n, B / j
  have hS_odd : Odd S := by
    have h2k_mem : 2 ^ k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨Nat.pow_pos (by decide), h2k_le⟩
    have hsplit : B / 2 ^ k + ∑ j ∈ (Finset.Icc 1 n).erase (2 ^ k), B / j = S :=
      Finset.add_sum_erase (Finset.Icc 1 n) (fun j => B / j) h2k_mem
    have hterm : B / 2 ^ k = oddProd := Nat.mul_div_right oddProd (Nat.pow_pos (by decide))
    have hrest_even : Even (∑ j ∈ (Finset.Icc 1 n).erase (2 ^ k), B / j) := by
      rw [even_iff_two_dvd]
      refine Finset.dvd_sum fun j hj => ?_
      rw [Finset.mem_erase] at hj
      exact h2_dvd_div j hj.2 hj.1
    rw [← hsplit, hterm]
    exact hodd_prod.add_even hrest_even
  have hB_harm : (B : ℚ) * harmonic n = (S : ℚ) := by
    rw [harmonic_eq_sum_Icc, Finset.mul_sum]
    push_cast [S]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hj_pos)
    have hmul : ((B / j : ℕ) : ℚ) * (j : ℚ) = (B : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hj_dvd_B j hj)
    rw [← div_eq_mul_inv, div_eq_iff hj_ne, hmul]
  have hrat_eq : (B : ℚ) * ((harmonic n).num : ℚ) = (S : ℚ) * ((harmonic n).den : ℚ) := by
    have hden_ne : ((harmonic n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (harmonic n).den_nz
    have hnd := (harmonic n).num_div_den
    calc
      (B : ℚ) * ((harmonic n).num : ℚ)
          = (B : ℚ) * (((harmonic n).num : ℚ) / ((harmonic n).den : ℚ)) * ((harmonic n).den : ℚ) := by
            rw [mul_assoc, div_mul_cancel₀ _ hden_ne]
      _ = ((B : ℚ) * harmonic n) * ((harmonic n).den : ℚ) := by rw [hnd]
      _ = (S : ℚ) * ((harmonic n).den : ℚ) := by rw [hB_harm]
  have hint_eq : (B : ℤ) * (harmonic n).num = (S : ℤ) * ((harmonic n).den : ℤ) := by
    exact_mod_cast hrat_eq
  have hnat_eq : B * (harmonic n).num.natAbs = S * (harmonic n).den := by
    have h := congr_arg Int.natAbs hint_eq
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have h2_dvd_num : 2 ∣ (harmonic n).num.natAbs := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q.natAbs, ?_⟩
    have h := congr_arg Int.natAbs hq
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have h2_dvd_rhs : 2 ∣ S * (harmonic n).den := by
    rw [← hnat_eq]
    exact dvd_mul_of_dvd_right h2_dvd_num B
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2_dvd_rhs with h2S | h2den
  · exact (Nat.not_even_iff_odd.mpr hS_odd) (even_iff_two_dvd.mpr h2S)
  · have hgcd : 2 ∣ Nat.gcd (harmonic n).num.natAbs (harmonic n).den :=
      Nat.dvd_gcd h2_dvd_num h2den
    rw [(harmonic n).reduced] at hgcd
    omega

end EswarathasanLevineConjecture
