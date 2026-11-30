import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Mathoverflow17560

private def fwdDiff : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | j + 1, g => fun t => fwdDiff j g (t + 1) - fwdDiff j g t

private lemma fwdDiff_const_mul (j : ℕ) (c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    fwdDiff j (fun u => c * g u) t = c * fwdDiff j g t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    simp only [fwdDiff, ih]
    ring

private lemma fwdDiff_int (g : ℝ → ℝ) (hg : ∀ n : ℕ, ∃ z : ℤ, g (n : ℝ) = z) :
    ∀ j n : ℕ, ∃ z : ℤ, fwdDiff j g (n : ℝ) = z := by
  intro j
  induction j with
  | zero => exact hg
  | succ j ih =>
    intro n
    obtain ⟨z1, hz1⟩ := ih (n + 1)
    obtain ⟨z2, hz2⟩ := ih n
    refine ⟨z1 - z2, ?_⟩
    simp only [fwdDiff]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [← hcast, hz1, hz2]
    push_cast
    rfl

private lemma hasDerivAt_fwdDiff (j : ℕ) (g g' : ℝ → ℝ)
    (hg : ∀ u : ℝ, 0 < u → HasDerivAt g (g' u) u) :
    ∀ u : ℝ, 0 < u → HasDerivAt (fwdDiff j g) (fwdDiff j g' u) u := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    intro u hu
    have h1 : HasDerivAt (fun x => fwdDiff j g (x + 1)) (fwdDiff j g' (u + 1)) u := by
      have hshift : HasDerivAt (fun x : ℝ => x + 1) 1 u := (hasDerivAt_id u).add_const 1
      have hcomp := (ih (u + 1) (by linarith)).comp u hshift
      rw [mul_one] at hcomp
      exact hcomp
    exact h1.sub (ih u hu)

private lemma fwdDiff_rpow_mvt :
    ∀ j : ℕ, ∀ (α t : ℝ), 0 < t →
      ∃ c ∈ Set.Icc t (t + j),
        fwdDiff j (fun u => u ^ α) t = (∏ i ∈ Finset.range j, (α - (i : ℝ))) * c ^ (α - (j : ℝ)) := by
  intro j
  induction j with
  | zero =>
    intro α t _
    refine ⟨t, ⟨le_refl t, by simp⟩, ?_⟩
    simp [fwdDiff]
  | succ j ih =>
    intro α t ht
    let g : ℝ → ℝ := fun u => u ^ α
    let g' : ℝ → ℝ := fun u => α * u ^ (α - 1)
    have hderiv_g : ∀ u : ℝ, 0 < u → HasDerivAt g (g' u) u := by
      intro u hu
      exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))
    have hderiv_j : ∀ u : ℝ, 0 < u → HasDerivAt (fwdDiff j g) (fwdDiff j g' u) u :=
      hasDerivAt_fwdDiff j g g' hderiv_g
    have hcont : ContinuousOn (fwdDiff j g) (Set.Icc t (t + 1)) := fun u hu =>
      (hderiv_j u (by linarith [hu.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ u ∈ Set.Ioo t (t + 1), HasDerivAt (fwdDiff j g) (fwdDiff j g' u) u :=
      fun u hu => hderiv_j u (by linarith [hu.1])
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fwdDiff j g) (fwdDiff j g') (by linarith : t < t + 1) hcont hdiff
    have hstep : fwdDiff (j + 1) g t = α * fwdDiff j (fun u => u ^ (α - 1)) s := by
      have h1 : fwdDiff j g' s = fwdDiff j g (t + 1) - fwdDiff j g t := by
        have hden : (t + 1) - t = 1 := by ring
        rw [hden, div_one] at hslope
        exact hslope
      dsimp only [fwdDiff]
      rw [← h1]
      exact fwdDiff_const_mul j α (fun u => u ^ (α - 1)) s
    obtain ⟨c, hc, hc_eq⟩ := ih (α - 1) s (by linarith [hs.1])
    refine ⟨c, ⟨by linarith [hs.1, hc.1], by push_cast; linarith [hs.2, hc.2]⟩, ?_⟩
    rw [hstep, hc_eq, Finset.prod_range_succ']
    have hexp : α - 1 - (j : ℝ) = α - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hprod_eq : ∏ i ∈ Finset.range j, (α - 1 - (i : ℝ)) =
        ∏ i ∈ Finset.range j, (α - ((i + 1 : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast; ring
    rw [hexp, hprod_eq]
    simp only [Nat.cast_zero, sub_zero]
    ring

theorem mathoverflow_17560.variants.all_nats {x : ℝ} (hx : ∀ n : ℕ, ∃ m : ℕ, (n : ℝ) ^ x = m) :
    ∃ m : ℕ, x = m := by
  have hx_nonneg : 0 ≤ x := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨m, hm⟩ := hx 2
    have hpos : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
    have hlt1 : (2 : ℝ) ^ x < 1 := by
      calc (2 : ℝ) ^ x < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
        _ = 1 := Real.rpow_zero 2
    rw [Nat.cast_ofNat] at hm
    rw [hm] at hpos hlt1
    have hm_pos : 0 < m := by exact_mod_cast hpos
    have hm_lt1 : m < 1 := by exact_mod_cast hlt1
    omega
  by_contra hnot_nat
  push_neg at hnot_nat
  set k : ℕ := Nat.floor x + 1
  have hx_lt_k : x < (k : ℝ) := by
    dsimp only [k]
    push_cast
    exact Nat.lt_floor_add_one x
  set P : ℝ := ∏ i ∈ Finset.range k, (x - (i : ℝ))
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact sub_ne_zero.mpr (hnot_nat i)
  have hP_pos : 0 < |P| := abs_pos.mpr hP_ne
  set δ : ℝ := (k : ℝ) - x
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set n : ℕ := Nat.floor (|P| ^ (1 / δ)) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt : |P| ^ (1 / δ) < (n : ℝ) := by
    dsimp only [n]
    push_cast
    exact Nat.lt_floor_add_one _
  have hP_lt_nd : |P| < (n : ℝ) ^ δ := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hP_pos) _) hn_gt hδ_pos
    rw [← Real.rpow_mul (le_of_lt hP_pos), one_div_mul_cancel (ne_of_gt hδ_pos), Real.rpow_one] at hpow
    exact hpow
  obtain ⟨c, hc, hc_eq⟩ := fwdDiff_rpow_mvt k x (n : ℝ) hn_pos
  have hc_pos : 0 < c := by linarith [hc.1]
  have hcrpow_pos : 0 < c ^ (x - (k : ℝ)) := Real.rpow_pos_of_pos hc_pos _
  have hcrpow_le : c ^ (x - (k : ℝ)) ≤ (n : ℝ) ^ (x - (k : ℝ)) := by
    have h1 : (n : ℝ) ^ δ ≤ c ^ δ := Real.rpow_le_rpow (le_of_lt hn_pos) hc.1 (le_of_lt hδ_pos)
    have hneg : x - (k : ℝ) = -δ := by dsimp only [δ]; ring
    rw [hneg, Real.rpow_neg (le_of_lt hc_pos), Real.rpow_neg (le_of_lt hn_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos δ) h1
  have habs_lt1 : |fwdDiff k (fun u => u ^ x) (n : ℝ)| < 1 := by
    rw [hc_eq, abs_mul, abs_of_pos hcrpow_pos]
    have hneg : x - (k : ℝ) = -δ := by dsimp only [δ]; ring
    calc |P| * c ^ (x - (k : ℝ))
        ≤ |P| * (n : ℝ) ^ (x - (k : ℝ)) := mul_le_mul_of_nonneg_left hcrpow_le (le_of_lt hP_pos)
      _ = |P| * ((n : ℝ) ^ δ)⁻¹ := by rw [hneg, Real.rpow_neg (le_of_lt hn_pos)]
      _ < (n : ℝ) ^ δ * ((n : ℝ) ^ δ)⁻¹ :=
          mul_lt_mul_of_pos_right hP_lt_nd (inv_pos.mpr (Real.rpow_pos_of_pos hn_pos δ))
      _ = 1 := mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hn_pos δ))
  have habs_pos : 0 < |fwdDiff k (fun u => u ^ x) (n : ℝ)| := by
    rw [hc_eq, abs_mul, abs_of_pos hcrpow_pos]
    exact mul_pos hP_pos hcrpow_pos
  have hint_g : ∀ m : ℕ, ∃ z : ℤ, (m : ℝ) ^ x = z := by
    intro m
    obtain ⟨q, hq⟩ := hx m
    exact ⟨q, by simpa using hq⟩
  obtain ⟨z, hz⟩ := fwdDiff_int (fun u => u ^ x) hint_g k n
  rw [hz] at habs_pos habs_lt1
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at habs_pos
    exact lt_irrefl 0 habs_pos
  have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    exact_mod_cast h1
  linarith

end Mathoverflow17560
