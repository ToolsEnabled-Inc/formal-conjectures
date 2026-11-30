import Mathlib.Data.Real.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Real MvPolynomial

namespace Hilbert17

noncomputable def f : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1

private noncomputable def e (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma eq_e (m : Fin 2 →₀ ℕ) : m = e (m 0) (m 1) := by
  ext i
  fin_cases i
  · simp [e]
  · simp [e]

private lemma e_add (a₁ b₁ a₂ b₂ : ℕ) : e a₁ b₁ + e a₂ b₂ = e (a₁ + a₂) (b₁ + b₂) := by
  ext i
  fin_cases i
  · simp [e]
  · simp [e]

private lemma coeff_f (m : Fin 2 →₀ ℕ) :
    f.coeff m =
      (if m = e 4 2 then 1 else 0) +
      (if m = e 2 4 then 1 else 0) -
      3 * (if m = e 2 2 then 1 else 0) +
      (if m = e 0 0 then 1 else 0) := by
  have h1 : (X 0 : MvPolynomial (Fin 2) ℝ) ^ 4 * X 1 ^ 2 = monomial (e 4 2) 1 := by
    simp only [e, X, monomial_pow, one_pow, monomial_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h2 : (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 4 = monomial (e 2 4) 1 := by
    simp only [e, X, monomial_pow, one_pow, monomial_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h3 : (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 2 = monomial (e 2 2) 1 := by
    simp only [e, X, monomial_pow, one_pow, monomial_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h4 : (1 : MvPolynomial (Fin 2) ℝ) = monomial (e 0 0) 1 := by
    have he0 : e 0 0 = 0 := by simp [e]
    rw [he0]; rfl
  unfold f
  rw [mul_assoc (3 : MvPolynomial (Fin 2) ℝ), h1, h2, h3, h4,
    show (3 : MvPolynomial (Fin 2) ℝ) = C 3 from rfl]
  have hadd : ∀ p q : MvPolynomial (Fin 2) ℝ, (p + q).coeff m = p.coeff m + q.coeff m :=
    fun p q => map_add (MvPolynomial.coeffAddMonoidHom m) p q
  have hsub : ∀ p q : MvPolynomial (Fin 2) ℝ, (p - q).coeff m = p.coeff m - q.coeff m :=
    fun p q => map_sub (MvPolynomial.coeffAddMonoidHom m) p q
  rw [hadd, hsub, hadd, coeff_C_mul, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
  simp only [eq_comm]

private lemma coeff_f_eq_zero_of_ne {m : Fin 2 →₀ ℕ}
    (h1 : m ≠ e 4 2) (h2 : m ≠ e 2 4) (h3 : m ≠ e 2 2) (h4 : m ≠ e 0 0) :
    f.coeff m = 0 := by
  rw [coeff_f, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  ring

private lemma coeff_f_22 : f.coeff (e 2 2) = -3 := by
  have h1 : e 2 2 ≠ e 4 2 := fun h => by have := congrArg (fun g => g 0) h; simp [e] at this
  have h2 : e 2 2 ≠ e 2 4 := fun h => by have := congrArg (fun g => g 1) h; simp [e] at this
  have h4 : e 2 2 ≠ e 0 0 := fun h => by have := congrArg (fun g => g 0) h; simp [e] at this
  rw [coeff_f, if_neg h1, if_neg h2, if_pos rfl, if_neg h4]
  ring

private lemma f_support_mem {m : Fin 2 →₀ ℕ} (hm : f.coeff m ≠ 0) :
    m = e 4 2 ∨ m = e 2 4 ∨ m = e 2 2 ∨ m = e 0 0 := by
  by_contra h
  push_neg at h
  exact hm (coeff_f_eq_zero_of_ne h.1 h.2.1 h.2.2.1 h.2.2.2)

private lemma coeff_sq_eq_sq_of_unique (p : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ)
    (huniq : ∀ u v : Fin 2 →₀ ℕ, u + v = m + m → p.coeff u ≠ 0 → p.coeff v ≠ 0 → u = m ∧ v = m) :
    (p ^ 2).coeff (m + m) = (p.coeff m) ^ 2 := by
  rw [sq, coeff_mul]
  rw [Finset.sum_eq_single (m, m)]
  · ring
  · rintro ⟨u, v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    by_contra hnz
    have hu : p.coeff u ≠ 0 := left_ne_zero_of_mul hnz
    have hv : p.coeff v ≠ 0 := right_ne_zero_of_mul hnz
    obtain ⟨rfl, rfl⟩ := huniq u v huv hu hv
    exact hne rfl
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr rfl)

theorem f_not_sum_of_squares :
    ¬∃ (n : ℕ) (hn : 0 < n) (S : Fin n → MvPolynomial (Fin 2) ℝ), f = ∑ i, S i ^ 2 := by
  rintro ⟨n, hn, S, hf_eq⟩
  let U : Finset (Fin 2 →₀ ℕ) := Finset.univ.biUnion (fun i => (S i).support)
  have hmemU : ∀ (i : Fin n) (m : Fin 2 →₀ ℕ), (S i).coeff m ≠ 0 → m ∈ U := by
    intro i m hm
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_support_iff.mpr hm⟩
  have hmax_weight : ∀ (w : (Fin 2 →₀ ℕ) → ℕ),
      (∀ u v, w (u + v) = w u + w v) →
      (∀ u ∈ U, ∀ v ∈ U, w u = w v → u = v) →
      ∀ m ∈ U, ∃ m' ∈ U, w m ≤ w m' ∧ f.coeff (m' + m') ≠ 0 := by
    intro w hadd hinj m hm
    obtain ⟨m', hm'U, hm'_max⟩ := Finset.exists_max_image U w ⟨m, hm⟩
    refine ⟨m', hm'U, hm'_max m hm, ?_⟩
    have hcoeff : f.coeff (m' + m') = ∑ i : Fin n, ((S i).coeff m') ^ 2 := by
      rw [hf_eq, coeff_sum]
      refine Finset.sum_congr rfl fun i _ => coeff_sq_eq_sq_of_unique (S i) m' ?_
      intro u v huv hu hv
      have huU : u ∈ U := hmemU i u hu
      have hvU : v ∈ U := hmemU i v hv
      have hwu : w u ≤ w m' := hm'_max u huU
      have hwv : w v ≤ w m' := hm'_max v hvU
      have hw_eq : w u + w v = w m' + w m' := by
        rw [← hadd u v, huv, hadd m' m']
      have hu_eq : w u = w m' := by omega
      have hv_eq : w v = w m' := by omega
      exact ⟨hinj u huU m' hm'U hu_eq, hinj v hvU m' hm'U hv_eq⟩
    rw [hcoeff]
    have hne_i : ∃ i : Fin n, (S i).coeff m' ≠ 0 := by
      rw [Finset.mem_biUnion] at hm'U
      obtain ⟨i, _, hi⟩ := hm'U
      exact ⟨i, mem_support_iff.mp hi⟩
    obtain ⟨i₀, hi₀⟩ := hne_i
    have hpos : 0 < ∑ i : Fin n, ((S i).coeff m') ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    exact ne_of_gt hpos
  let B : ℕ := 1 + U.sup (fun m => m 0 + m 1)
  have hB_gt : ∀ m ∈ U, m 0 < B ∧ m 1 < B := by
    intro m hm
    have hle : m 0 + m 1 ≤ U.sup (fun m => m 0 + m 1) := Finset.le_sup (f := fun m => m 0 + m 1) hm
    omega
  have hm0_le2 : ∀ m ∈ U, m 0 ≤ 2 := by
    intro m hm
    let w : (Fin 2 →₀ ℕ) → ℕ := fun g => B * g 0 + g 1
    have hadd : ∀ u v, w (u + v) = w u + w v := fun u v => by
      simp only [w, Finsupp.coe_add, Pi.add_apply]; ring
    have hinj : ∀ u ∈ U, ∀ v ∈ U, w u = w v → u = v := by
      intro u hu v hv heq
      have hBu := (hB_gt u hu).2
      have hBv := (hB_gt v hv).2
      dsimp only [w] at heq
      have h0 : u 0 = v 0 := by nlinarith
      have h1 : u 1 = v 1 := by nlinarith
      rw [eq_e u, eq_e v, h0, h1]
    obtain ⟨m', hm'U, hle, hnz⟩ := hmax_weight w hadd hinj m hm
    have hcases := f_support_mem hnz
    have hm'0_le2 : m' 0 ≤ 2 := by
      rcases hcases with h | h | h | h <;>
        (have := congrArg (fun g => g 0) h; simp [e] at this; omega)
    have hBm := (hB_gt m hm).2
    have hBm' := (hB_gt m' hm'U).2
    dsimp only [w] at hle
    nlinarith
  have hm1_le2 : ∀ m ∈ U, m 1 ≤ 2 := by
    intro m hm
    let w : (Fin 2 →₀ ℕ) → ℕ := fun g => B * g 1 + g 0
    have hadd : ∀ u v, w (u + v) = w u + w v := fun u v => by
      simp only [w, Finsupp.coe_add, Pi.add_apply]; ring
    have hinj : ∀ u ∈ U, ∀ v ∈ U, w u = w v → u = v := by
      intro u hu v hv heq
      have hBu := (hB_gt u hu).1
      have hBv := (hB_gt v hv).1
      dsimp only [w] at heq
      have h1 : u 1 = v 1 := by nlinarith
      have h0 : u 0 = v 0 := by nlinarith
      rw [eq_e u, eq_e v, h0, h1]
    obtain ⟨m', hm'U, hle, hnz⟩ := hmax_weight w hadd hinj m hm
    have hcases := f_support_mem hnz
    have hm'1_le2 : m' 1 ≤ 2 := by
      rcases hcases with h | h | h | h <;>
        (have := congrArg (fun g => g 1) h; simp [e] at this; omega)
    have hBm := (hB_gt m hm).1
    have hBm' := (hB_gt m' hm'U).1
    dsimp only [w] at hle
    nlinarith
  have hsum_le3 : ∀ m ∈ U, m 0 + m 1 ≤ 3 := by
    intro m hm
    let w : (Fin 2 →₀ ℕ) → ℕ := fun g => B * (g 0 + g 1) + g 0
    have hadd : ∀ u v, w (u + v) = w u + w v := fun u v => by
      simp only [w, Finsupp.coe_add, Pi.add_apply]; ring
    have hinj : ∀ u ∈ U, ∀ v ∈ U, w u = w v → u = v := by
      intro u hu v hv heq
      have hBu := (hB_gt u hu).1
      have hBv := (hB_gt v hv).1
      dsimp only [w] at heq
      have hs : u 0 + u 1 = v 0 + v 1 := by nlinarith
      have h0 : u 0 = v 0 := by nlinarith
      have h1 : u 1 = v 1 := by omega
      rw [eq_e u, eq_e v, h0, h1]
    obtain ⟨m', hm'U, hle, hnz⟩ := hmax_weight w hadd hinj m hm
    have hcases := f_support_mem hnz
    have hm's_le3 : m' 0 + m' 1 ≤ 3 := by
      rcases hcases with h | h | h | h <;>
        (have h0 := congrArg (fun g => g 0) h; have h1 := congrArg (fun g => g 1) h;
         simp [e] at h0 h1; omega)
    have hBm := (hB_gt m hm).1
    have hBm' := (hB_gt m' hm'U).1
    dsimp only [w] at hle
    nlinarith
  have hkill : ∀ (m : Fin 2 →₀ ℕ), f.coeff (m + m) = 0 →
      (∀ u ∈ U, ∀ v ∈ U, u + v = m + m → u = m ∧ v = m) → m ∉ U := by
    intro m hf0 huniq hmU
    have hcoeff : f.coeff (m + m) = ∑ i : Fin n, ((S i).coeff m) ^ 2 := by
      rw [hf_eq, coeff_sum]
      refine Finset.sum_congr rfl fun i _ => coeff_sq_eq_sq_of_unique (S i) m ?_
      intro u v huv hu hv
      exact huniq u (hmemU i u hu) v (hmemU i v hv) huv
    rw [Finset.mem_biUnion] at hmU
    obtain ⟨i₀, _, hi₀⟩ := hmU
    have hpos : 0 < ∑ i : Fin n, ((S i).coeff m) ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (mem_support_iff.mp hi₀)⟩
    linarith
  have h20 : e 2 0 ∉ U := by
    refine hkill (e 2 0) ?_ ?_
    · rw [e_add]; apply coeff_f_eq_zero_of_ne <;> (intro h; have := congrArg (fun g => g 0) h; have := congrArg (fun g => g 1) h; simp [e] at *)
    · intro u hu v hv huv
      have hu0 := hm0_le2 u hu; have hv0 := hm0_le2 v hv
      have h0 := congrArg (fun g => g 0) huv; have h1 := congrArg (fun g => g 1) huv
      simp [e] at h0 h1
      exact ⟨by rw [eq_e u]; congr 1 <;> omega, by rw [eq_e v]; congr 1 <;> omega⟩
  have h02 : e 0 2 ∉ U := by
    refine hkill (e 0 2) ?_ ?_
    · rw [e_add]; apply coeff_f_eq_zero_of_ne <;> (intro h; have := congrArg (fun g => g 0) h; have := congrArg (fun g => g 1) h; simp [e] at *)
    · intro u hu v hv huv
      have hu1 := hm1_le2 u hu; have hv1 := hm1_le2 v hv
      have h0 := congrArg (fun g => g 0) huv; have h1 := congrArg (fun g => g 1) huv
      simp [e] at h0 h1
      exact ⟨by rw [eq_e u]; congr 1 <;> omega, by rw [eq_e v]; congr 1 <;> omega⟩
  have h10 : e 1 0 ∉ U := by
    refine hkill (e 1 0) ?_ ?_
    · rw [e_add]; apply coeff_f_eq_zero_of_ne <;> (intro h; have := congrArg (fun g => g 0) h; have := congrArg (fun g => g 1) h; simp [e] at *)
    · intro u hu v hv huv
      have h0 := congrArg (fun g => g 0) huv; have h1 := congrArg (fun g => g 1) huv
      simp [e] at h0 h1
      have hu_ne2 : u 0 ≠ 2 := fun h => h20 (by rw [eq_e u, h, show u 1 = 0 by omega] at hu; exact hu)
      have hv_ne2 : v 0 ≠ 2 := fun h => h20 (by rw [eq_e v, h, show v 1 = 0 by omega] at hv; exact hv)
      exact ⟨by rw [eq_e u]; congr 1 <;> omega, by rw [eq_e v]; congr 1 <;> omega⟩
  have h01 : e 0 1 ∉ U := by
    refine hkill (e 0 1) ?_ ?_
    · rw [e_add]; apply coeff_f_eq_zero_of_ne <;> (intro h; have := congrArg (fun g => g 0) h; have := congrArg (fun g => g 1) h; simp [e] at *)
    · intro u hu v hv huv
      have h0 := congrArg (fun g => g 0) huv; have h1 := congrArg (fun g => g 1) huv
      simp [e] at h0 h1
      have hu_ne2 : u 1 ≠ 2 := fun h => h02 (by rw [eq_e u, h, show u 0 = 0 by omega] at hu; exact hu)
      have hv_ne2 : v 1 ≠ 2 := fun h => h02 (by rw [eq_e v, h, show v 0 = 0 by omega] at hv; exact hv)
      exact ⟨by rw [eq_e u]; congr 1 <;> omega, by rw [eq_e v]; congr 1 <;> omega⟩
  have h22_eq : f.coeff (e 2 2) = ∑ i : Fin n, ((S i).coeff (e 1 1)) ^ 2 := by
    have he22 : e 1 1 + e 1 1 = e 2 2 := by rw [e_add]
    rw [← he22, hf_eq, coeff_sum]
    refine Finset.sum_congr rfl fun i _ => coeff_sq_eq_sq_of_unique (S i) (e 1 1) ?_
    intro u v huv hu hv
    have huU := hmemU i u hu
    have hvU := hmemU i v hv
    have hus := hsum_le3 u huU
    have hvs := hsum_le3 v hvU
    have h0 := congrArg (fun g => g 0) huv; have h1 := congrArg (fun g => g 1) huv
    simp [e] at h0 h1
    have hu_n10 : ¬(u 0 = 1 ∧ u 1 = 0) := fun ⟨a, b⟩ => h10 (by rw [eq_e u, a, b] at huU; exact huU)
    have hu_n01 : ¬(u 0 = 0 ∧ u 1 = 1) := fun ⟨a, b⟩ => h01 (by rw [eq_e u, a, b] at huU; exact huU)
    have hu_n20 : ¬(u 0 = 2 ∧ u 1 = 0) := fun ⟨a, b⟩ => h20 (by rw [eq_e u, a, b] at huU; exact huU)
    have hu_n02 : ¬(u 0 = 0 ∧ u 1 = 2) := fun ⟨a, b⟩ => h02 (by rw [eq_e u, a, b] at huU; exact huU)
    have hv_n10 : ¬(v 0 = 1 ∧ v 1 = 0) := fun ⟨a, b⟩ => h10 (by rw [eq_e v, a, b] at hvU; exact hvU)
    have hv_n01 : ¬(v 0 = 0 ∧ v 1 = 1) := fun ⟨a, b⟩ => h01 (by rw [eq_e v, a, b] at hvU; exact hvU)
    have hv_n20 : ¬(v 0 = 2 ∧ v 1 = 0) := fun ⟨a, b⟩ => h20 (by rw [eq_e v, a, b] at hvU; exact hvU)
    have hv_n02 : ¬(v 0 = 0 ∧ v 1 = 2) := fun ⟨a, b⟩ => h02 (by rw [eq_e v, a, b] at hvU; exact hvU)
    exact ⟨by rw [eq_e u]; congr 1 <;> omega, by rw [eq_e v]; congr 1 <;> omega⟩
  have hnonneg : 0 ≤ ∑ i : Fin n, ((S i).coeff (e 1 1)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [coeff_f_22] at h22_eq
  linarith

end Hilbert17
