import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

namespace ProthPrime

def IsProthNumber (N : ℕ) : Prop :=
  ∃ k n : ℕ, Odd k ∧ 1 ≤ n ∧ k < 2 ^ n ∧ N = k * 2 ^ n + 1

theorem proth_primality_criterion (N : ℕ) (hN : IsProthNumber N) :
    N.Prime ↔ ∃ a : ZMod N, a ^ ((N - 1) / 2) = -1 := by
  obtain ⟨k, n, hk_odd, hn_ge1, hk_lt, rfl⟩ := hN
  have hk_pos : 1 ≤ k := hk_odd.pos
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn_ge1
  have hN_ge3 : 3 ≤ k * 2 ^ n + 1 := by nlinarith
  have hhalf : (k * 2 ^ n + 1 - 1) / 2 = k * 2 ^ (n - 1) := by
    have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [Nat.add_sub_cancel, hpow, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [hhalf]
  constructor
  · -- (→) If N is prime, (ZMod N)ˣ is cyclic of even order N - 1 = k * 2^n; generator g gives g^((N-1)/2) = -1
    intro hprime
    haveI : Fact (k * 2 ^ n + 1).Prime := ⟨hprime⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (k * 2 ^ n + 1))ˣ)
    have hord : orderOf g = k * 2 ^ n := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime hprime, Nat.add_sub_cancel]
    refine ⟨(g : ZMod (k * 2 ^ n + 1)), ?_⟩
    set x : ZMod (k * 2 ^ n + 1) := (g : ZMod (k * 2 ^ n + 1)) ^ (k * 2 ^ (n - 1))
    have hx_sq : x ^ 2 = 1 := by
      have hpow : 2 ^ (n - 1) * 2 = 2 ^ n := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      calc
        x ^ 2 = ((g ^ (k * 2 ^ (n - 1) * 2) : (ZMod (k * 2 ^ n + 1))ˣ) : ZMod (k * 2 ^ n + 1)) := by
          simp only [x, Units.val_pow_eq_pow_val, ← pow_mul]
        _ = ((g ^ (k * 2 ^ n) : (ZMod (k * 2 ^ n + 1))ˣ) : ZMod (k * 2 ^ n + 1)) := by
          rw [mul_assoc, hpow]
        _ = ((g ^ (orderOf g) : (ZMod (k * 2 ^ n + 1))ˣ) : ZMod (k * 2 ^ n + 1)) := by
          congr 2; exact hord.symm
        _ = 1 := by rw [pow_orderOf_eq_one, Units.val_one]
    have hx_ne_one : x ≠ 1 := by
      intro hx1
      have hg1 : g ^ (k * 2 ^ (n - 1)) = 1 := Units.ext (by simpa only [x, Units.val_pow_eq_pow_val, Units.val_one] using hx1)
      have hdvd : orderOf g ∣ k * 2 ^ (n - 1) := orderOf_dvd_of_pow_eq_one hg1
      rw [hord] at hdvd
      have hpos : 0 < k * 2 ^ (n - 1) := Nat.mul_pos hk_pos (Nat.pow_pos (by decide))
      have hle : k * 2 ^ n ≤ k * 2 ^ (n - 1) := Nat.le_of_dvd hpos hdvd
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      have hpow_pos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
      nlinarith
    have hsq_eq : x = 1 ∨ x = -1 := sq_eq_one_iff.mp hx_sq
    exact hsq_eq.resolve_left hx_ne_one
  · -- (←) If a^(k * 2^(n-1)) = -1 in ZMod N, every prime factor p ∣ N satisfies 2^n ∣ p - 1, so p > √N!
    set M := k * 2 ^ n + 1
    rintro ⟨a, ha⟩
    set p := M.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ M := Nat.minFac_dvd M
    haveI : Fact p.Prime := ⟨hp_prime⟩
    have hp_odd : p ≠ 2 := by
      intro hp2
      rw [hp2] at hp_dvd
      have h2_dvd_k2n : 2 ∣ k * 2 ^ n := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k
      have h2_dvd_1 : 2 ∣ 1 := (Nat.dvd_add_right h2_dvd_k2n).mp hp_dvd
      omega
    let f : ZMod M →+* ZMod p := ZMod.castHom hp_dvd (ZMod p)
    set b : ZMod p := f a
    have hb_half : b ^ (k * 2 ^ (n - 1)) = -1 := by
      dsimp only [b]
      rw [← map_pow, ha, map_neg, map_one]
    have hb_full : b ^ (k * 2 ^ n) = 1 := by
      have hpow : 2 ^ (n - 1) * 2 = 2 ^ n := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      calc
        b ^ (k * 2 ^ n) = b ^ (k * 2 ^ (n - 1) * 2) := by rw [mul_assoc, hpow]
        _ = (b ^ (k * 2 ^ (n - 1))) ^ 2 := pow_mul b _ 2
        _ = (-1 : ZMod p) ^ 2 := by rw [hb_half]
        _ = 1 := by ring
    have hb_ne_zero : b ≠ 0 := by
      intro hb0
      have hpos : 0 < k * 2 ^ n := Nat.mul_pos hk_pos (Nat.pow_pos (by decide))
      rw [hb0, zero_pow (ne_of_gt hpos)] at hb_full
      exact zero_ne_one hb_full
    have hneg1_ne_1 : (-1 : ZMod p) ≠ 1 := by
      intro h1
      have h2 : (2 : ZMod p) = 0 := by
        have : (1 : ZMod p) + 1 = 1 + (-1) := by rw [h1]
        simpa only [one_add_one_eq_two, add_neg_cancel] using this
      have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      have hge2 : 2 ≤ p := hp_prime.two_le
      omega
    -- orderOf b divides k * 2^n but NOT k * 2^(n-1), hence 2^n ∣ orderOf b
    have hord_dvd : orderOf b ∣ k * 2 ^ n := orderOf_dvd_of_pow_eq_one hb_full
    have hord_ndvd : ¬ (orderOf b ∣ k * 2 ^ (n - 1)) := by
      intro hd
      have h1 : b ^ (k * 2 ^ (n - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      rw [hb_half] at h1
      exact hneg1_ne_1 h1
    have h2n_dvd_ord : 2 ^ n ∣ orderOf b := by
      -- Since orderOf b ∣ k * 2^n and k is odd, v_2(orderOf b) ≤ n; if < n then orderOf b ∣ k * 2^(n-1)!
      have hord_pos : 0 < orderOf b := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k * 2 ^ n, Nat.mul_pos hk_pos (Nat.pow_pos (by decide)), hb_full⟩)
      -- Write orderOf b = 2^e * m with m odd
      set e := (orderOf b).factorization 2
      have he_dvd : 2 ^ e ∣ orderOf b := Nat.ordProj_dvd (orderOf b) 2
      obtain ⟨m, hm⟩ := he_dvd
      have hm_odd : ¬ 2 ∣ m := by
        intro h2m
        have h2succ : 2 ^ (e + 1) ∣ orderOf b := by
          obtain ⟨r, hr⟩ := h2m
          refine ⟨r, ?_⟩
          rw [hm, hr, pow_succ]
          ring
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (ne_of_gt hord_pos)).mp h2succ
        omega
      have hm_cop : Nat.Coprime m (2 ^ n) :=
        Nat.Coprime.pow_right n (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd).symm
      have hm_dvd_k : m ∣ k := by
        have h1 : m ∣ k * 2 ^ n := dvd_trans ⟨2 ^ e, by rw [mul_comm, ← hm]⟩ hord_dvd
        exact hm_cop.dvd_of_dvd_mul_right h1
      have he_ge_n : n ≤ e := by
        by_contra hlt
        have he_le : e ≤ n - 1 := by omega
        have h2e_dvd : 2 ^ e ∣ 2 ^ (n - 1) := Nat.pow_dvd_pow 2 he_le
        have hd : orderOf b ∣ k * 2 ^ (n - 1) := by
          rw [hm, mul_comm]
          exact mul_dvd_mul hm_dvd_k h2e_dvd
        exact hord_ndvd hd
      exact dvd_trans (Nat.pow_dvd_pow 2 he_ge_n) ⟨m, hm⟩
    -- By Fermat's Little Theorem, b^(p-1) = 1, so orderOf b ∣ p - 1, hence 2^n ∣ p - 1
    have hflt : b ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb_ne_zero
    have h2n_dvd_pm1 : 2 ^ n ∣ p - 1 := dvd_trans h2n_dvd_ord (orderOf_dvd_of_pow_eq_one hflt)
    have hpm1_pos : 0 < p - 1 := by have := hp_prime.two_le; omega
    have hp_ge : 2 ^ n + 1 ≤ p := by
      have := Nat.le_of_dvd hpm1_pos h2n_dvd_pm1
      omega
    -- If M were composite, minFac M ^ 2 ≤ M, contradicting p ≥ 2^n + 1 and k < 2^n!
    by_contra hnot_prime
    have hsq_le : p ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hnot_prime
    have hsq_gt : M < p ^ 2 := by
      have h1 : (2 ^ n + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge 2
      have h2 : k * 2 ^ n + 1 < (2 ^ n + 1) ^ 2 := by nlinarith
      omega
    omega

end ProthPrime
