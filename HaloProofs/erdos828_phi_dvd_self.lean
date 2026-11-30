import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos828

open scoped Nat

private lemma totient_pow_two_mul_pow_three (a b : ℕ) (ha : 0 < a) :
    φ (2 ^ a * 3 ^ b) ∣ 2 ^ a * 3 ^ b := by
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    Nat.Coprime.pow a b (by decide)
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two ha]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [pow_zero, Nat.totient_one, mul_one, show 2 - 1 = 1 by rfl]
    refine ⟨2, ?_⟩
    have ha' : 2 ^ a = 2 ^ (a - 1) * 2 := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    rw [ha']
  · rw [Nat.totient_prime_pow Nat.prime_three hb]
    refine ⟨3, ?_⟩
    have ha' : 2 ^ a = 2 ^ (a - 1) * 2 := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    have hb' : 3 ^ b = 3 ^ (b - 1) * 3 := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
    rw [ha', hb']
    ring

theorem erdos_828.variants.phi_dvd_self_iff_pow2_pow3 {n : ℕ} :
    φ n ∣ n ↔ n ≤ 1 ∨ ∃ᵉ (a > 0) (b), n = 2 ^ a * 3 ^ b := by
  constructor
  · intro hdvd
    rcases le_or_gt n 1 with hn1 | hn2
    · exact Or.inl hn1
    · right
      -- Use totient_mul_prod_primeFactors: φ n * ∏ p ∈ n.primeFactors, p = n * ∏ p ∈ n.primeFactors, (p - 1)
      have hn0 : n ≠ 0 := by omega
      obtain ⟨k, hk⟩ := hdvd
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        exact hn0 hk
      have hprod_eq : k * ∏ p ∈ n.primeFactors, (p - 1) = ∏ p ∈ n.primeFactors, p := by
        have hphi_pos : 0 < φ n := Nat.totient_pos.mpr (by omega)
        have hnat : φ n * ∏ p ∈ n.primeFactors, p = n * ∏ p ∈ n.primeFactors, (p - 1) :=
          Nat.totient_mul_prod_primeFactors n
        have hnat' : φ n * ∏ p ∈ n.primeFactors, p = φ n * (k * ∏ p ∈ n.primeFactors, (p - 1)) := by
          rw [hnat, ← mul_assoc, ← hk]
        exact (Nat.mul_left_cancel hphi_pos hnat').symm
      -- Let S be the odd prime factors of n
      let S := n.primeFactors.filter (fun p => p ≠ 2)
      have hS_odd : ∀ p ∈ S, Odd p ∧ p.Prime ∧ 3 ≤ p := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp.1
        have hodd : Odd p := hpr.odd_of_ne_two hp.2
        exact ⟨hodd, hpr, by have := hpr.two_le; omega⟩
      -- Every p ∈ S has 2 ∣ (p - 1), so 2 ^ S.card ∣ ∏ p ∈ n.primeFactors, (p - 1)
      have h2pow_dvd_lhs : 2 ^ S.card ∣ ∏ p ∈ n.primeFactors, (p - 1) := by
        have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
        have h1 : 2 ^ S.card ∣ ∏ p ∈ S, (p - 1) := by
          rw [← Finset.prod_const]
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
          obtain ⟨⟨m, hm⟩, _, _⟩ := hS_odd p hp
          exact ⟨m, by omega⟩
        exact dvd_trans h1 (Finset.prod_dvd_prod_of_subset S n.primeFactors _ hsub)
      have h2pow_dvd_rhs : 2 ^ S.card ∣ ∏ p ∈ n.primeFactors, p :=
        dvd_trans h2pow_dvd_lhs (dvd_mul_of_dvd_right (dvd_refl _) k |> fun h => hprod_eq ▸ h)
      -- Helper: if 2 divides a Finset product of naturals, 2 divides some element
      have h2_dvd_prod : ∀ s : Finset ℕ, 2 ∣ ∏ p ∈ s, p → ∃ p ∈ s, 2 ∣ p := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          intro h2
          simp only [Finset.prod_empty] at h2
          omega
        | cons a s ha ih =>
          intro h2
          rw [Finset.prod_cons] at h2
          rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h2a | h2s
          · exact ⟨a, Finset.mem_cons_self a s, h2a⟩
          · obtain ⟨p, hp, h2p⟩ := ih h2s
            exact ⟨p, Finset.mem_cons_of_mem hp, h2p⟩
      -- Since ∏ p ∈ n.primeFactors, p is squarefree, 2^2 = 4 does NOT divide it!
      have h4_ndvd : ¬ (2 ^ 2 ∣ ∏ p ∈ n.primeFactors, p) := by
        intro h4
        by_cases h2mem : 2 ∈ n.primeFactors
        · rw [← Finset.mul_prod_erase n.primeFactors (fun p => p) h2mem] at h4
          have h2_dvd_rest : 2 ∣ ∏ p ∈ n.primeFactors.erase 2, p := by
            have : 2 * 2 ∣ 2 * ∏ p ∈ n.primeFactors.erase 2, p := by
              simpa only [sq] using h4
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp this
          obtain ⟨p, hp, h2p⟩ := h2_dvd_prod _ h2_dvd_rest
          rw [Finset.mem_erase] at hp
          have hpr := Nat.prime_of_mem_primeFactors hp.2
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2p
          exact hp.1 this.symm
        · have h2_dvd : 2 ∣ ∏ p ∈ n.primeFactors, p :=
            dvd_trans ⟨2, by rfl⟩ h4
          obtain ⟨p, hp, h2p⟩ := h2_dvd_prod _ h2_dvd
          have hpr := Nat.prime_of_mem_primeFactors hp
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2p
          exact h2mem (this ▸ hp)
      have hS_le1 : S.card ≤ 1 := by
        by_contra hge2
        have h2le : 2 ≤ S.card := by omega
        exact h4_ndvd (dvd_trans (Nat.pow_dvd_pow 2 h2le) h2pow_dvd_rhs)
      -- Moreover 2 ∈ n.primeFactors (if S is empty then since n > 1, 2 must be in primeFactors;
      -- if S has an odd prime p, then 2 ∣ p - 1 ∣ ∏ p, so 2 ∈ n.primeFactors!)
      have h2_mem : 2 ∈ n.primeFactors := by
        rcases Finset.eq_empty_or_nonempty S with hSe | ⟨p, hp⟩
        · obtain ⟨q, hq⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
          have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq.1, hq.2, hn0⟩
          by_contra h2n
          have : q ∈ S := Finset.mem_filter.mpr ⟨hq_mem, fun hq2 => h2n (hq2 ▸ hq_mem)⟩
          rw [hSe] at this
          exact Finset.notMem_empty q this
        · have h2_dvd : 2 ∣ ∏ q ∈ n.primeFactors, q := by
            have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
            exact dvd_trans (by simpa using Nat.pow_dvd_pow 2 h1) h2pow_dvd_rhs
          obtain ⟨q, hq, h2q⟩ := h2_dvd_prod _ h2_dvd
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors hq)).mp h2q
          exact this ▸ hq
      -- Every prime factor of n is either 2 or 3!
      have hall_2_or_3 : ∀ p ∈ n.primeFactors, p = 2 ∨ p = 3 := by
        intro p hp
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        · right
          have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, hp2⟩
          have hS_eq : S = {p} := by
            have hc1 : S.card = 1 := le_antisymm hS_le1 (Finset.card_pos.mpr ⟨p, hpS⟩)
            obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
            rw [hq] at hpS
            rw [Finset.mem_singleton] at hpS
            rw [hq, hpS]
          have hpf_eq : n.primeFactors = {2, p} := by
            ext q
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hq
              by_cases hq2 : q = 2
              · exact Or.inl hq2
              · right
                have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hq, hq2⟩
                rw [hS_eq, Finset.mem_singleton] at hqS
                exact hqS
            · rintro (rfl | rfl)
              · exact h2_mem
              · exact hp
          rw [hpf_eq, Finset.prod_pair (Ne.symm hp2), Finset.prod_pair (Ne.symm hp2)] at hprod_eq
          -- hprod_eq : k * ((2 - 1) * (p - 1)) = 2 * p
          have hsimp : k * (p - 1) = 2 * p := by simpa using hprod_eq
          have hp3 : 3 ≤ p := (hS_odd p hpS).2.2
          have hpm1_dvd : p - 1 ∣ 2 * p := ⟨k, by rw [← hsimp]; ring⟩
          have h2p : 2 * p = 2 * (p - 1) + 2 := by omega
          rw [h2p] at hpm1_dvd
          have hpm1_dvd2 : p - 1 ∣ 2 := (Nat.dvd_add_right (dvd_mul_left (p - 1) 2)).mp hpm1_dvd
          have hle2 : p - 1 ≤ 2 := Nat.le_of_dvd (by decide) hpm1_dvd2
          omega
      -- Now recover n = 2 ^ a * 3 ^ b from factorization!
      refine ⟨n.factorization 2, ?_, n.factorization 3, ?_⟩
      · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (Nat.dvd_of_mem_primeFactors h2_mem)
      · have hfac := Nat.prod_factorization_pow_eq_self hn0
        -- n.factorization.support = n.primeFactors ⊆ {2, 3}
        have hsub : n.factorization.support ⊆ {2, 3} := by
          intro p hp
          rw [Nat.support_factorization] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hall_2_or_3 p hp
        rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)] at hfac
        rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at hfac
        exact hfac.symm
  · rintro (hn1 | ⟨a, ha, b, rfl⟩)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl <;> simp
    · exact totient_pow_two_mul_pow_three a b ha

end Erdos828
