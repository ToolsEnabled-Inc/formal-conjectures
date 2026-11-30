import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

open scoped Polynomial

namespace Erdos1114

theorem erdos_1114.variants.rolle {N : ℕ} {a d : ℝ} (hd : 0 < d) {f : ℝ[X]}
    (hdegree : f.natDegree = N + 1)
    (hroots : ∀ j : ℕ, j ≤ N → f.eval (a + d * j) = 0) :
    (∀ k : ℕ, k < N →
      ∃! x : ℝ, x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)) ∧ f.derivative.eval x = 0) ∧
    (∀ x : ℝ, f.derivative.eval x = 0 →
      ∃ k : ℕ, k < N ∧ x ∈ Set.Ioo (a + d * k) (a + d * (k + 1))) := by
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdegree
    omega
  have hderiv_coeff : f.derivative.coeff N ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hlc : f.coeff (N + 1) ≠ 0 := by
      rw [← hdegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have hnat : ((N : ℝ) + 1) ≠ 0 := by positivity
    exact mul_ne_zero hlc hnat
  have hderiv_ne : f.derivative ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hderiv_coeff
    exact hderiv_coeff rfl
  have hderiv_deg : f.derivative.natDegree = N := by
    have hle : f.derivative.natDegree ≤ N := by
      have h1 := Polynomial.natDegree_derivative_le f
      omega
    have hge : N ≤ f.derivative.natDegree := Polynomial.le_natDegree_of_ne_zero hderiv_coeff
    omega
  have hrolle : ∀ k : ℕ, k < N →
      ∃ x : ℝ, x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)) ∧ f.derivative.eval x = 0 := by
    intro k hk
    have hlt : a + d * (k : ℝ) < a + d * ((k : ℝ) + 1) := by linarith
    have heq : f.eval (a + d * (k : ℝ)) = f.eval (a + d * ((k : ℝ) + 1)) := by
      have h1 := hroots k (by omega)
      have h2 := hroots (k + 1) (by omega)
      push_cast at h2
      rw [h1, h2]
    have hcont : ContinuousOn (fun t => f.eval t) (Set.Icc (a + d * (k : ℝ)) (a + d * ((k : ℝ) + 1))) :=
      fun t _ => (f.hasDerivAt t).continuousAt.continuousWithinAt
    obtain ⟨x, hx_mem, hx_deriv⟩ :=
      exists_deriv_eq_zero hlt hcont heq
    refine ⟨x, hx_mem, ?_⟩
    rw [← (f.hasDerivAt x).deriv]
    exact hx_deriv
  classical
  let c : Fin N → ℝ := fun k => (hrolle k.1 k.2).choose
  have hc_mem : ∀ k : Fin N, c k ∈ Set.Ioo (a + d * (k.1 : ℝ)) (a + d * ((k.1 : ℝ) + 1)) :=
    fun k => (hrolle k.1 k.2).choose_spec.1
  have hc_root : ∀ k : Fin N, f.derivative.eval (c k) = 0 :=
    fun k => (hrolle k.1 k.2).choose_spec.2
  have hdisj_Ioo : ∀ {j k : ℕ} {x : ℝ},
      x ∈ Set.Ioo (a + d * (j : ℝ)) (a + d * ((j : ℝ) + 1)) →
      x ∈ Set.Ioo (a + d * (k : ℝ)) (a + d * ((k : ℝ) + 1)) →
      j = k := by
    intro j k x hj hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hlt
      have hmul : d * ((j : ℝ) + 1) ≤ d * (k : ℝ) := mul_le_mul_of_nonneg_left hle (le_of_lt hd)
      linarith [hj.2, hk.1]
    · have hle : ((k : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hgt
      have hmul : d * ((k : ℝ) + 1) ≤ d * (j : ℝ) := mul_le_mul_of_nonneg_left hle (le_of_lt hd)
      linarith [hk.2, hj.1]
  have hc_inj : Function.Injective c := by
    intro j k hjk
    have hj := hc_mem j
    have hk := hc_mem k
    rw [hjk] at hj
    exact Fin.ext (hdisj_Ioo hj hk)
  let S : Finset ℝ := Finset.univ.image c
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_fin]
  have hS_sub : S ⊆ f.derivative.roots.toFinset := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨k, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hderiv_ne]
    exact hc_root k
  have hroots_card : f.derivative.roots.toFinset.card ≤ N := by
    calc f.derivative.roots.toFinset.card
        ≤ f.derivative.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.derivative.natDegree := Polynomial.card_roots' _
      _ = N := hderiv_deg
  have hS_eq : S = f.derivative.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  constructor
  · intro k hk
    refine ⟨c ⟨k, hk⟩, ⟨hc_mem ⟨k, hk⟩, hc_root ⟨k, hk⟩⟩, ?_⟩
    rintro x ⟨hx_Ioo, hx_zero⟩
    have hx_in_S : x ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hderiv_ne]
      exact hx_zero
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx_in_S
    obtain ⟨j, rfl⟩ := hx_in_S
    have hj_eq : j.1 = k := hdisj_Ioo (hc_mem j) hx_Ioo
    have hfin : j = ⟨k, hk⟩ := Fin.ext hj_eq
    rw [hfin]
  · intro x hx_zero
    have hx_in_S : x ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hderiv_ne]
      exact hx_zero
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx_in_S
    obtain ⟨k, rfl⟩ := hx_in_S
    exact ⟨k.1, k.2, hc_mem k⟩

end Erdos1114
