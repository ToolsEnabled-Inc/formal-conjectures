import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OeisA193279

def a (n : ℕ) : ℕ :=
  (n.properDivisors.powerset.image (fun s : Finset ℕ => ∑ x ∈ s, x)).card - 1

private lemma sum_two_pow_range (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), 2 ^ j = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.pow_pos (by decide)
    have h2 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ, mul_two]
    omega

private lemma sum_divisors_two_pow (k : ℕ) :
    ∑ d ∈ (2 ^ k).divisors, d = 2 ^ (k + 1) - 1 := by
  have hdiv : (2 ^ k).divisors = (Finset.range (k + 1)).image (fun j => 2 ^ j) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hdvd, _⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.pow_dvd_pow 2 (by omega), pow_ne_zero k (by decide)⟩
  rw [hdiv, Finset.sum_image]
  · exact sum_two_pow_range k
  · intro x _ y _ hxy
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hxy

private lemma even_perfect_form (n : ℕ) (hperf : n.Perfect) (heven : Even n) :
    ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k * (2 ^ (k + 1) - 1) := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  have hsum_div : ∑ d ∈ n.divisors, d = 2 * n := by
    have hins := Nat.insert_self_properDivisors hn_ne
    have hnot : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
    rw [← hins, Finset.sum_insert hnot, hperf.1, two_mul]
  set k := n.factorization 2
  set m := n / 2 ^ k
  have hn_eq : 2 ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hk_ge1 : 1 ≤ k := by
    have h2n : 2 ∣ n := even_iff_two_dvd.mp heven
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn_ne).mp (by simpa using h2n)
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hn_eq.symm ▸ hn_pos)
  have hm_odd : ¬ 2 ∣ m := by
    intro h2m
    obtain ⟨r, hr⟩ := h2m
    have hpow : 2 ^ (k + 1) ∣ n := by
      refine ⟨r, ?_⟩
      calc n = 2 ^ k * m := hn_eq.symm
        _ = 2 ^ k * (2 * r) := by rw [hr]
        _ = 2 ^ (k + 1) * r := by rw [pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn_ne).mp hpow
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    Nat.Coprime.pow_left k (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd)
  have hsig_mul : ∑ d ∈ n.divisors, d = (∑ d ∈ (2 ^ k).divisors, d) * (∑ d ∈ m.divisors, d) := by
    have h1 := (@ArithmeticFunction.isMultiplicative_sigma 1).map_mul_of_coprime hcop
    simp only [ArithmeticFunction.sigma_apply, pow_one] at h1
    rwa [hn_eq] at h1
  set p := 2 ^ (k + 1) - 1
  have hp_add : p + 1 = 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide)
    omega
  have hp_ge3 : 3 ≤ p := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have heq_main : p * (∑ d ∈ m.divisors, d) = 2 ^ (k + 1) * m := by
    calc p * (∑ d ∈ m.divisors, d)
        = (∑ d ∈ (2 ^ k).divisors, d) * (∑ d ∈ m.divisors, d) := by rw [sum_divisors_two_pow]
      _ = ∑ d ∈ n.divisors, d := hsig_mul.symm
      _ = 2 * n := hsum_div
      _ = 2 * (2 ^ k * m) := by rw [← hn_eq]
      _ = 2 ^ (k + 1) * m := by rw [pow_succ']; ring
  have hcop_p : Nat.Coprime p (2 ^ (k + 1)) := by
    rw [← hp_add]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p))
  have hp_dvd_m : p ∣ m := hcop_p.dvd_of_dvd_mul_left ⟨∑ d ∈ m.divisors, d, heq_main.symm⟩
  obtain ⟨q, hq⟩ := hp_dvd_m
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hsum_m : ∑ d ∈ m.divisors, d = m + q := by
    have hmul : p * (∑ d ∈ m.divisors, d) = p * (m + q) := by
      calc p * (∑ d ∈ m.divisors, d) = 2 ^ (k + 1) * m := heq_main
        _ = (p + 1) * (p * q) := by rw [hp_add, hq]
        _ = p * (p * q + q) := by ring
        _ = p * (m + q) := by rw [← hq]
    exact Nat.mul_left_cancel (by omega : 0 < p) hmul
  have hq_eq1 : q = 1 := by
    by_contra hq_ne1
    have hq_gt1 : 1 < q := by omega
    have hq_lt_m : q < m := by nlinarith
    have hsub : ({1, q, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      rcases hx with rfl | rfl | rfl
      · exact ⟨one_dvd m, ne_of_gt hm_pos⟩
      · exact ⟨⟨p, by rw [hq, mul_comm]⟩, ne_of_gt hm_pos⟩
      · exact ⟨dvd_refl m, ne_of_gt hm_pos⟩
    have hsum_ge : 1 + q + m ≤ ∑ d ∈ m.divisors, d := by
      have hle := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
      have hcard3 : ∑ d ∈ ({1, q, m} : Finset ℕ), d = 1 + q + m := by
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
          Finset.sum_singleton]
        omega
      omega
    omega
  refine ⟨k, hk_ge1, ?_⟩
  rw [← hn_eq, hq, hq_eq1, mul_one]

private lemma binary_rep_range (m : ℕ) :
    ((Finset.range (m + 1)).image (fun j => 2 ^ j)).powerset.image (fun s => ∑ x ∈ s, x) =
      Finset.range (2 ^ (m + 1)) := by
  induction m with
  | zero =>
    ext y
    simp only [zero_add, Finset.range_one, Finset.image_singleton, pow_zero, pow_one]
    have hpow : ({1} : Finset ℕ).powerset = {∅, {1}} := by decide
    rw [hpow]
    simp only [Finset.image_insert, Finset.image_singleton, Finset.sum_empty, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
    omega
  | succ m ih =>
    set A := (Finset.range (m + 1)).image (fun j => 2 ^ j)
    have hIns : (Finset.range (m + 1 + 1)).image (fun j => 2 ^ j) = insert (2 ^ (m + 1)) A := by
      rw [Finset.range_add_one, Finset.image_insert]
    have hnot : 2 ^ (m + 1) ∉ A := by
      simp only [A, Finset.mem_image, Finset.mem_range]
      rintro ⟨j, hj, heq⟩
      have hlt : 2 ^ j < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
      omega
    rw [hIns]
    ext y
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_range]
    constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases hmem : 2 ^ (m + 1) ∈ s
      · have hs' : s.erase (2 ^ (m + 1)) ⊆ A := by
          intro x hx
          rw [Finset.mem_erase] at hx
          have := hs hx.2
          rw [Finset.mem_insert] at this
          exact this.resolve_left hx.1
        have hsum_in : ∑ x ∈ s.erase (2 ^ (m + 1)), x ∈ Finset.range (2 ^ (m + 1)) := by
          rw [← ih, Finset.mem_image]
          exact ⟨s.erase (2 ^ (m + 1)), Finset.mem_powerset.mpr hs', rfl⟩
        rw [Finset.mem_range] at hsum_in
        rw [← Finset.add_sum_erase s (fun x => x) hmem]
        have hpow : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ, mul_two]
        omega
      · have hs' : s ⊆ A := by
          intro x hx
          have := hs hx
          rw [Finset.mem_insert] at this
          exact this.resolve_left (fun h => hmem (h ▸ hx))
        have hsum_in : ∑ x ∈ s, x ∈ Finset.range (2 ^ (m + 1)) := by
          rw [← ih, Finset.mem_image]
          exact ⟨s, Finset.mem_powerset.mpr hs', rfl⟩
        rw [Finset.mem_range] at hsum_in
        have hpow : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ, mul_two]
        omega
    · intro hy
      by_cases hlt : y < 2 ^ (m + 1)
      · have hmem : y ∈ Finset.range (2 ^ (m + 1)) := Finset.mem_range.mpr hlt
        rw [← ih, Finset.mem_image] at hmem
        obtain ⟨s, hs, rfl⟩ := hmem
        rw [Finset.mem_powerset] at hs
        exact ⟨s, Finset.Subset.trans hs (Finset.subset_insert _ _), rfl⟩
      · have hpow : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ, mul_two]
        have hmem : y - 2 ^ (m + 1) ∈ Finset.range (2 ^ (m + 1)) := Finset.mem_range.mpr (by omega)
        rw [← ih, Finset.mem_image] at hmem
        obtain ⟨s, hs, hsum⟩ := hmem
        rw [Finset.mem_powerset] at hs
        refine ⟨insert (2 ^ (m + 1)) s, Finset.insert_subset_insert _ hs, ?_⟩
        rw [Finset.sum_insert (fun h => hnot (hs h)), hsum]
        omega

theorem a_eq_self_of_perfect_of_even (n : ℕ) (hperf : n.Perfect) (heven : Even n) :
    a n = n := by
  obtain ⟨k, hk_pos, rfl⟩ := even_perfect_form n hperf heven
  set p := 2 ^ (k + 1) - 1
  have hp_add : p + 1 = 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide)
    omega
  have hp_gt2 : 2 < p := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hp_odd : ¬ 2 ∣ p := by
    intro h2p
    have h2_2k : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    rw [← hp_add] at h2_2k
    have h2_1 : 2 ∣ 1 := (Nat.dvd_add_right h2p).mp h2_2k
    omega
  let A : Finset ℕ := (Finset.range (k + 1)).image (fun j => 2 ^ j)
  let B : Finset ℕ := (Finset.range k).image (fun j => 2 ^ j * p)
  have hA_sub : A ⊆ (2 ^ k * p).properDivisors := by
    intro x hx
    simp only [A, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) p, ?_⟩
    have hle : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    nlinarith
  have hB_sub : B ⊆ (2 ^ k * p).properDivisors := by
    intro x hx
    simp only [B, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Nat.mem_properDivisors]
    refine ⟨mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) p, ?_⟩
    have hlt : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by decide) hj
    exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_image, Finset.mem_range] at hxA hxB
    obtain ⟨j1, _, rfl⟩ := hxA
    obtain ⟨j2, _, heq⟩ := hxB
    have hp_dvd : p ∣ 2 ^ j1 := ⟨2 ^ j2, by rw [mul_comm, heq]⟩
    have hcop : Nat.Coprime p (2 ^ j1) :=
      Nat.Coprime.pow_right j1 (Nat.prime_two.coprime_iff_not_dvd.mpr hp_odd).symm
    have hp_dvd1 : p ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hp_dvd)
    have := Nat.le_of_dvd (by decide) hp_dvd1
    omega
  have himg_eq : (2 ^ k * p).properDivisors.powerset.image (fun s : Finset ℕ => ∑ x ∈ s, x) =
      Finset.range (2 ^ k * p + 1) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_range]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hle : ∑ x ∈ s, x ≤ ∑ x ∈ (2 ^ k * p).properDivisors, x :=
        Finset.sum_le_sum_of_subset hs
      rw [hperf.1] at hle
      omega
    · intro hm
      have hp_pos : 0 < p := by omega
      have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      set q := min (m / p) (2 ^ k - 1)
      have hq_lt : q < 2 ^ k := by omega
      have hqp_le : q * p ≤ m := by
        have h1 : q ≤ m / p := min_le_left _ _
        calc q * p ≤ (m / p) * p := Nat.mul_le_mul_right p h1
          _ ≤ m := Nat.div_mul_le_self m p
      set r := m - q * p
      have hr_lt : r < 2 ^ (k + 1) := by
        by_cases hle : m / p ≤ 2 ^ k - 1
        · have hq_eq : q = m / p := min_eq_left hle
          have hr_lt_p : r < p := by
            dsimp only [r]; rw [hq_eq]
            have hdm : (m / p) * p + m % p = m := by linarith [Nat.div_add_mod m p]
            have hmod : m % p < p := Nat.mod_lt m hp_pos
            omega
          omega
        · have hq_eq : q = 2 ^ k - 1 := min_eq_right (by omega)
          have hr_le_p : r ≤ p := by
            dsimp only [r]; rw [hq_eq]
            have : (2 ^ k - 1) * p + p = 2 ^ k * p := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h2k_pos]
            omega
          omega
      have hr_mem : r ∈ Finset.range (2 ^ (k + 1)) := Finset.mem_range.mpr hr_lt
      rw [← binary_rep_range k, Finset.mem_image] at hr_mem
      obtain ⟨sA, hsA, hsumA⟩ := hr_mem
      rw [Finset.mem_powerset] at hsA
      have hq_mem : q ∈ Finset.range (2 ^ ((k - 1) + 1)) := by
        rw [show k - 1 + 1 = k by omega]
        exact Finset.mem_range.mpr hq_lt
      rw [← binary_rep_range (k - 1), Finset.mem_image] at hq_mem
      obtain ⟨sQ, hsQ, hsumQ⟩ := hq_mem
      rw [Finset.mem_powerset] at hsQ
      let sB := sQ.image (· * p)
      have hsB_sub : sB ⊆ B := by
        intro x hx
        simp only [sB, Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hyA := hsQ hy
        simp only [Finset.mem_image, Finset.mem_range] at hyA
        obtain ⟨j, hj, rfl⟩ := hyA
        simp only [B, Finset.mem_image, Finset.mem_range]
        exact ⟨j, by omega, rfl⟩
      have hsumB : ∑ x ∈ sB, x = q * p := by
        rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hp_pos h),
          ← Finset.sum_mul, hsumQ]
      have hdisj_s : Disjoint sA sB := hAB_disj.mono hsA hsB_sub
      refine ⟨sA ∪ sB, Finset.union_subset (hsA.trans hA_sub) (hsB_sub.trans hB_sub), ?_⟩
      rw [Finset.sum_union hdisj_s, hsumA, hsumB]
      omega
  unfold a
  rw [himg_eq, Finset.card_range, Nat.add_sub_cancel]

end OeisA193279
