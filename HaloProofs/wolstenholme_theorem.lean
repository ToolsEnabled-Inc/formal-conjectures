import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace WolstenholmePrime

private lemma factorial_mul_prod_Ico (p m : ℕ) :
    p.factorial * ∏ k ∈ Finset.Ico 1 (m + 1), (p + k) = (p + m).factorial := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hIco : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIco, Finset.prod_insert hnot, ← mul_assoc, mul_comm p.factorial (p + (m + 1)), mul_assoc, ih]
    rw [show p + (m + 1) = (p + m) + 1 by omega, Nat.factorial_succ]

private lemma choose_mul_factorial_eq_prod (p : ℕ) (hp : 1 ≤ p) :
    (2 * p - 1).choose (p - 1) * (p - 1).factorial = ∏ k ∈ Finset.Ico 1 p, (p + k) := by
  have h1 : (2 * p - 1).choose (p - 1) * (p - 1).factorial * p.factorial = (2 * p - 1).factorial := by
    have hle : p - 1 ≤ 2 * p - 1 := by omega
    have hsub : 2 * p - 1 - (p - 1) = p := by omega
    simpa only [hsub] using Nat.choose_mul_factorial_mul_factorial hle
  have h2 : p.factorial * ∏ k ∈ Finset.Ico 1 p, (p + k) = (2 * p - 1).factorial := by
    have := factorial_mul_prod_Ico p (p - 1)
    simpa only [show p - 1 + 1 = p by omega, show p + (p - 1) = 2 * p - 1 by omega] using this
  have hpos : 0 < p.factorial := Nat.factorial_pos p
  have h3 : p.factorial * ((2 * p - 1).choose (p - 1) * (p - 1).factorial) =
      p.factorial * ∏ k ∈ Finset.Ico 1 p, (p + k) := by
    rw [mul_comm, h1, h2]
  exact Nat.mul_left_cancel hpos h3

private lemma two_mul_prod_one_add {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (s : Finset α) (x : R) (hx3 : x ^ 3 = 0) (f : α → R) :
    2 * ∏ k ∈ s, (1 + x * f k) =
      2 + 2 * x * (∑ k ∈ s, f k) + x ^ 2 * ((∑ k ∈ s, f k) ^ 2 - ∑ k ∈ s, f k ^ 2) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hstep : 2 * ((1 + x * f a) * ∏ k ∈ s, (1 + x * f k)) =
        (1 + x * f a) * (2 * ∏ k ∈ s, (1 + x * f k)) := by ring
    rw [hstep, ih]
    set A := ∑ k ∈ s, f k
    set B := ∑ k ∈ s, f k ^ 2
    have hcalc : (1 + x * f a) * (2 + 2 * x * A + x ^ 2 * (A ^ 2 - B)) =
        2 + 2 * x * (f a + A) + x ^ 2 * ((f a + A) ^ 2 - (f a ^ 2 + B)) +
          x ^ 3 * (f a * (A ^ 2 - B)) := by ring
    rw [hcalc, hx3, zero_mul, add_zero]

private lemma sum_inv_sq_eq_zero_zmod (p : ℕ) (hp : p.Prime) (hgt : 3 < p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  -- Map Ico 1 p to (univ : Finset (ZMod p)).erase 0
  have hS : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (x⁻¹) ^ 2 := by
    refine Finset.sum_nbij (fun k => (k : ZMod p)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0
      have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      have h1 := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt hb.2] at h1
      exact h1
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_erase] at hx
      refine ⟨x.val, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨?_, x.val_lt⟩), ZMod.natCast_zmod_val x⟩
      have hval0 : x.val ≠ 0 := fun h0 => hx.1 (by rw [← ZMod.natCast_zmod_val x, h0]; simp)
      omega
    · intro k _; rfl
  rw [hS]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  set T := ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (x⁻¹) ^ 2
  have hperm : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, ((2 * x)⁻¹) ^ 2 = T := by
    refine Finset.sum_nbij (fun x => 2 * x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨mul_ne_zero h2_ne hx.1, Finset.mem_univ _⟩
    · intro a _ b _ hab
      exact mul_left_cancel₀ h2_ne hab
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_erase] at hy
      refine ⟨2⁻¹ * y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero h2_ne) hy.1, Finset.mem_univ _⟩), ?_⟩
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul]
    · intro x _; rfl
  have hscale : (4 : ZMod p) * T = T := by
    have h4 : (4 : ZMod p) * ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, ((2 * x)⁻¹) ^ 2 = T := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_inv, mul_pow]
      have h42 : (4 : ZMod p) * (2⁻¹ : ZMod p) ^ 2 = 1 := by
        have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
        rw [this, ← mul_pow, mul_inv_cancel₀ h2_ne, one_pow]
      rw [← mul_assoc, h42, one_mul]
    rwa [hperm] at h4
  have h3T : (3 : ZMod p) * T = 0 := by
    have : (3 : ZMod p) * T = (4 : ZMod p) * T - T := by ring
    rw [this, hscale, sub_self]
  exact (mul_eq_zero.mp h3T).resolve_left h3_ne

theorem wolstenholme_theorem (p : ℕ) (h : p > 3) (hp : Nat.Prime p) :
    (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3] := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  set R := ZMod (p ^ 3)
  have hp_pos : 0 < p := hp.pos
  have hp3_zero : (p : R) ^ 3 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ 3)
  -- Helper: any k ∈ Ico 1 p is a unit in ZMod (p^3)
  have hcop : ∀ k ∈ Finset.Ico 1 p, Nat.Coprime k (p ^ 3) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine Nat.Coprime.pow_right 3 ?_
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      omega
  let u : ℕ → R := fun k =>
    if hk : k ∈ Finset.Ico 1 p then ((ZMod.unitOfCoprime k (hcop k hk))⁻¹ : Rˣ) else 0
  have hu_mul : ∀ k ∈ Finset.Ico 1 p, (k : R) * u k = 1 := by
    intro k hk
    simp only [u, dif_pos hk]
    change ((ZMod.unitOfCoprime k (hcop k hk) : Rˣ) : R) * ((ZMod.unitOfCoprime k (hcop k hk))⁻¹ : Rˣ) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  -- Projection from ZMod (p^3) to ZMod p
  let proj : R →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)
  have hproj_u : ∀ k ∈ Finset.Ico 1 p, proj (u k) = (k : ZMod p)⁻¹ := by
    intro k hk
    have hk_ne : (k : ZMod p) ≠ 0 := by
      rw [Finset.mem_Ico] at hk
      intro h0
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
      omega
    have h1 : (k : ZMod p) * proj (u k) = 1 := by
      have h2 := congrArg proj (hu_mul k hk)
      rw [map_mul, map_natCast, map_one] at h2
      exact h2
    exact (inv_eq_of_mul_eq_one_right h1).symm
  -- Key lifting lemma: if proj z = 0 in ZMod p, then (p : R) ^ 2 * z = 0 in ZMod (p^3)
  have hlift : ∀ z : R, proj z = 0 → (p : R) ^ 2 * z = 0 := by
    intro z hz
    have hval : (z.val : ZMod p) = 0 := by
      have h1 : proj (z.val : R) = (z.val : ZMod p) := map_natCast proj z.val
      rw [ZMod.natCast_zmod_val, hz] at h1
      exact h1.symm
    have hdvd : p ∣ z.val := (ZMod.natCast_eq_zero_iff z.val p).mp hval
    obtain ⟨q, hq⟩ := hdvd
    rw [← ZMod.natCast_zmod_val z, hq]
    push_cast
    calc
      (p : R) ^ 2 * ((p : R) * (q : R)) = (p : R) ^ 3 * (q : R) := by ring
      _ = 0 := by rw [hp3_zero, zero_mul]
  -- 1. p^2 * ∑ u_k^2 = 0 in ZMod (p^3)
  have hS2_zero : (p : R) ^ 2 * (∑ k ∈ Finset.Ico 1 p, u k ^ 2) = 0 := by
    apply hlift
    rw [map_sum]
    have hcongr : ∑ k ∈ Finset.Ico 1 p, proj (u k ^ 2) = ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_pow, hproj_u k hk]
    rw [hcongr]
    exact sum_inv_sq_eq_zero_zmod p hp h
  -- 2. Pair k with p - k to get 2 * ∑ u_k = p * ∑ u_k * u_{p - k}
  have hpair_u : ∀ k ∈ Finset.Ico 1 p, u k + u (p - k) = (p : R) * (u k * u (p - k)) := by
    intro k hk
    have hpk : p - k ∈ Finset.Ico 1 p := by
      rw [Finset.mem_Ico] at hk ⊢; omega
    have hsum_nat : (k : R) + ((p - k : ℕ) : R) = (p : R) := by
      rw [← Nat.cast_add, show k + (p - k) = p by rw [Finset.mem_Ico] at hk; omega]
    calc
      u k + u (p - k) = u k * ((p - k : ℕ) : R) * u (p - k) + ((k : R) * u k) * u (p - k) := by
        rw [mul_assoc, hu_mul (p - k) hpk, mul_one, hu_mul k hk, one_mul]
      _ = ((k : R) + ((p - k : ℕ) : R)) * (u k * u (p - k)) := by ring
      _ = (p : R) * (u k * u (p - k)) := by rw [hsum_nat]
  have h2S1 : (2 : R) * (∑ k ∈ Finset.Ico 1 p, u k) =
      (p : R) * (∑ k ∈ Finset.Ico 1 p, u k * u (p - k)) := by
    have hrev : ∑ k ∈ Finset.Ico 1 p, u (p - k) = ∑ k ∈ Finset.Ico 1 p, u k := by
      refine Finset.sum_nbij (fun k => p - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at hab; omega
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_Ico] at hy
        exact ⟨p - y, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro k _; rfl
    calc
      (2 : R) * (∑ k ∈ Finset.Ico 1 p, u k)
          = (∑ k ∈ Finset.Ico 1 p, u k) + (∑ k ∈ Finset.Ico 1 p, u (p - k)) := by rw [hrev, two_mul]
      _ = ∑ k ∈ Finset.Ico 1 p, (u k + u (p - k)) := (Finset.sum_add_distrib).symm
      _ = ∑ k ∈ Finset.Ico 1 p, (p : R) * (u k * u (p - k)) := Finset.sum_congr rfl hpair_u
      _ = (p : R) * (∑ k ∈ Finset.Ico 1 p, u k * u (p - k)) := (Finset.mul_sum _ _ _).symm
  have hprod_pair_proj : proj (∑ k ∈ Finset.Ico 1 p, u k * u (p - k)) = 0 := by
    rw [map_sum]
    have hcongr : ∑ k ∈ Finset.Ico 1 p, proj (u k * u (p - k)) =
        - ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hpk : p - k ∈ Finset.Ico 1 p := by rw [Finset.mem_Ico] at hk ⊢; omega
      rw [map_mul, hproj_u k hk, hproj_u (p - k) hpk]
      have hcast_sub : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (by rw [Finset.mem_Ico] at hk; omega), ZMod.natCast_self, zero_sub]
      rw [hcast_sub, inv_neg, mul_neg, sq]
    rw [hcongr, sum_inv_sq_eq_zero_zmod p hp h, neg_zero]
  have h2pS1_zero : (2 : R) * (p : R) * (∑ k ∈ Finset.Ico 1 p, u k) = 0 := by
    calc
      (2 : R) * (p : R) * (∑ k ∈ Finset.Ico 1 p, u k)
          = (p : R) * ((2 : R) * (∑ k ∈ Finset.Ico 1 p, u k)) := by ring
      _ = (p : R) ^ 2 * (∑ k ∈ Finset.Ico 1 p, u k * u (p - k)) := by rw [h2S1]; ring
      _ = 0 := hlift _ hprod_pair_proj
  have hp2S1sq_zero : (p : R) ^ 2 * (∑ k ∈ Finset.Ico 1 p, u k) ^ 2 = 0 := by
    have h2cop : Nat.Coprime 2 (p ^ 3) :=
      Nat.Coprime.pow_right 3 (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p; omega)
    let inv2 : R := ((ZMod.unitOfCoprime 2 h2cop)⁻¹ : Rˣ)
    have h2inv2 : (2 : R) * inv2 = 1 := by
      change ((ZMod.unitOfCoprime 2 h2cop : Rˣ) : R) * ((ZMod.unitOfCoprime 2 h2cop)⁻¹ : Rˣ) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hS1_eq : ∑ k ∈ Finset.Ico 1 p, u k =
        (p : R) * (inv2 * ∑ k ∈ Finset.Ico 1 p, u k * u (p - k)) := by
      calc
        ∑ k ∈ Finset.Ico 1 p, u k = ((2 : R) * inv2) * (∑ k ∈ Finset.Ico 1 p, u k) := by rw [h2inv2, one_mul]
        _ = inv2 * ((2 : R) * (∑ k ∈ Finset.Ico 1 p, u k)) := by ring
        _ = (p : R) * (inv2 * ∑ k ∈ Finset.Ico 1 p, u k * u (p - k)) := by rw [h2S1]; ring
    rw [hS1_eq]
    calc
      (p : R) ^ 2 * ((p : R) * (inv2 * ∑ k ∈ Finset.Ico 1 p, u k * u (p - k))) ^ 2
          = (p : R) ^ 3 * ((p : R) * (inv2 * ∑ k ∈ Finset.Ico 1 p, u k * u (p - k)) ^ 2) := by ring
      _ = 0 := by rw [hp3_zero, zero_mul]
  -- 3. Apply two_mul_prod_one_add!
  have hprod_one_add : (2 : R) * ∏ k ∈ Finset.Ico 1 p, (1 + (p : R) * u k) = 2 := by
    rw [two_mul_prod_one_add (Finset.Ico 1 p) (p : R) hp3_zero u]
    rw [h2pS1_zero, add_zero, mul_sub, hp2S1sq_zero, hS2_zero, sub_self, add_zero]
  -- 4. Multiply by (p - 1)! and cancel units 2 and (p - 1)!
  have hfac_eq : ((p - 1).factorial : R) = ∏ k ∈ Finset.Ico 1 p, (k : R) := by
    have hnat : (p - 1).factorial = ∏ k ∈ Finset.Ico 1 p, k := by
      have := factorial_mul_prod_Ico 0 (p - 1)
      simp only [Nat.factorial_zero, one_mul, zero_add, show p - 1 + 1 = p by omega] at this
      exact this.symm
    rw [hnat, Nat.cast_prod]
  have hprod_p_add : (∏ k ∈ Finset.Ico 1 p, ((p + k : ℕ) : R)) =
      ((p - 1).factorial : R) * ∏ k ∈ Finset.Ico 1 p, (1 + (p : R) * u k) := by
    rw [hfac_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    push_cast
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (k : R) (p : R), mul_assoc, hu_mul k hk, mul_one]
    ring
  have hchoose_cast : (((2 * p - 1).choose (p - 1) : ℕ) : R) * ((p - 1).factorial : R) =
      ∏ k ∈ Finset.Ico 1 p, ((p + k : ℕ) : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_prod, choose_mul_factorial_eq_prod p (by omega)]
  have h2_unit : IsUnit (2 : R) := by
    have h2cop : Nat.Coprime 2 (p ^ 3) :=
      Nat.Coprime.pow_right 3 (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p; omega)
    exact ⟨ZMod.unitOfCoprime 2 h2cop, rfl⟩
  have hfac_unit : IsUnit ((p - 1).factorial : R) := by
    rw [hfac_eq]
    refine isUnit_iff_exists_inv.mpr ⟨∏ k ∈ Finset.Ico 1 p, u k, ?_⟩
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hu_mul
  have hprod_eq_one : ∏ k ∈ Finset.Ico 1 p, (1 + (p : R) * u k) = 1 :=
    h2_unit.mul_left_cancel (by simpa only [mul_one] using hprod_one_add)
  rw [hprod_p_add, hprod_eq_one, mul_one] at hchoose_cast
  have hfinal : (((2 * p - 1).choose (p - 1) : ℕ) : R) = 1 :=
    hfac_unit.mul_right_cancel (by rw [one_mul]; exact hchoose_cast)
  simpa only [Nat.cast_one] using hfinal

end WolstenholmePrime
