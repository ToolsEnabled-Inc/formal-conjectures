import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos673

noncomputable def G (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)

theorem erdos_673.variants.tao (n m : ℕ) (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :
    ((n / m).divisors.card : ℝ) / m ≤ G n ∧ G n ≤ n.divisors.card := by
  have hfin : {d : ℕ | d ∣ n}.Finite := by
    have hsub : {d : ℕ | d ∣ n} ⊆ (n.divisors : Set ℕ) := by
      intro d hd
      exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hd, ne_of_gt hn⟩)
    exact n.divisors.finite_toSet.subset hsub
  have htoFinset : hfin.toFinset = n.divisors := by
    ext d
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Nat.mem_divisors]
    exact ⟨fun h => ⟨h, ne_of_gt hn⟩, fun h => h.1⟩
  have hcard : hfin.toFinset.card = n.divisors.card := congrArg Finset.card htoFinset
  have hnth_lt : ∀ i : Fin (n.divisors.card - 1),
      Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) (i + 1) := by
    intro i
    have hi_lt : (i : ℕ) < n.divisors.card - 1 := i.2
    have hlt_card : (i : ℕ) + 1 < hfin.toFinset.card := by rw [hcard]; omega
    exact Nat.nth_strictMonoOn hfin (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr hlt_card) (Nat.lt_succ_self i)
  have hnth_dvd : ∀ j : ℕ, j < n.divisors.card → Nat.nth (· ∣ n) j ∣ n := by
    intro j hj
    exact Nat.nth_mem_of_lt_card hfin (by rwa [hcard])
  have hnth_pos : ∀ j : ℕ, j < n.divisors.card → 0 < Nat.nth (· ∣ n) j := by
    intro j hj
    exact Nat.pos_of_dvd_of_pos (hnth_dvd j hj) hn
  have hcount_lt_card : ∀ d : ℕ, d ∣ n → Nat.count (· ∣ n) d < n.divisors.card := by
    intro d hd
    rw [Nat.count_eq_card_filter_range]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨d, Nat.mem_divisors.mpr ⟨hd, ne_of_gt hn⟩, by simp⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Nat.mem_divisors.mpr ⟨hx.2, ne_of_gt hn⟩
  constructor
  · -- Lower bound: τ(n/m) / m ≤ G n
    -- For each d ∈ (n / m).divisors, d ∣ n and m * d ∣ n with d < m * d,
    -- so d = Nat.nth (· ∣ n) i for a unique i < n.divisors.card - 1, and Nat.nth (· ∣ n) (i + 1) ≤ m * d!
    let idxOf : ℕ → ℕ := fun d => Nat.count (· ∣ n) d
    have hidx_spec : ∀ d ∈ (n / m).divisors,
        idxOf d < n.divisors.card - 1 ∧
        Nat.nth (· ∣ n) (idxOf d) = d ∧
        Nat.nth (· ∣ n) (idxOf d + 1) ≤ m * d := by
      intro d hd
      have hdm : d ∣ n / m := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (Nat.div_pos (Nat.le_of_dvd hn hmn) (by omega))
      have hmd_dvd : m * d ∣ n := by
        obtain ⟨q, hq⟩ := hdm
        refine ⟨q, ?_⟩
        have h1 : m * (n / m) = n := Nat.mul_div_cancel' hmn
        calc n = m * (n / m) := h1.symm
          _ = m * (d * q) := by rw [hq]
          _ = m * d * q := (mul_assoc _ _ _).symm
      have hd_dvd : d ∣ n := dvd_trans (dvd_mul_left d m) hmd_dvd
      have hcount_lt_d : idxOf d < n.divisors.card := hcount_lt_card d hd_dvd
      have hcount_lt_md : idxOf (m * d) < n.divisors.card := hcount_lt_card (m * d) hmd_dvd
      have hlt_d_md : d < m * d := by nlinarith
      have hcount_strict : idxOf d < idxOf (m * d) :=
        Nat.count_strict_mono hd_dvd hlt_d_md
      have hnth_d : Nat.nth (· ∣ n) (idxOf d) = d := Nat.nth_count hd_dvd
      have hnth_md : Nat.nth (· ∣ n) (idxOf (m * d)) = m * d := Nat.nth_count hmd_dvd
      have hnext_le : Nat.nth (· ∣ n) (idxOf d + 1) ≤ m * d := by
        rw [← hnth_md]
        exact (Nat.nth_strictMonoOn hfin).monotoneOn
          (Set.mem_Iio.mpr (by rw [hcard]; omega)) (Set.mem_Iio.mpr (by rw [hcard]; exact hcount_lt_md)) (by omega)
      exact ⟨by omega, hnth_d, hnext_le⟩
    -- Build the Finset S ⊆ Finset.univ of indices i = idxOf d for d ∈ (n / m).divisors
    let S : Finset (Fin (n.divisors.card - 1)) :=
      (n / m).divisors.attach.image (fun d => ⟨idxOf d.1, (hidx_spec d.1 d.2).1⟩)
    have hS_card : S.card = (n / m).divisors.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro a b hab
        have hval : idxOf a.1 = idxOf b.1 := congrArg Fin.val hab
        have ha := (hidx_spec a.1 a.2).2.1
        have hb := (hidx_spec b.1 b.2).2.1
        exact Subtype.ext (by rw [← ha, hval, hb])
    have hterm_ge : ∀ i ∈ S, (1 : ℝ) / m ≤ (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1) := by
      intro i hi
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hi
      obtain ⟨d, hd, rfl⟩ := hi
      obtain ⟨hlt, hnd, hnext⟩ := hidx_spec d hd
      have hnext_pos : (0 : ℝ) < (Nat.nth (· ∣ n) (idxOf d + 1) : ℝ) :=
        Nat.cast_pos.mpr (hnth_pos (idxOf d + 1) (by omega))
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnd_cast : (Nat.nth (· ∣ n) (idxOf d) : ℝ) = (d : ℝ) := by exact_mod_cast hnd
      dsimp only
      rw [hnd_cast, div_le_div_iff₀ hm_pos hnext_pos, one_mul]
      exact_mod_cast (mul_comm m d ▸ hnext)
    have hterm_nonneg : ∀ i : Fin (n.divisors.card - 1),
        0 ≤ (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1) := fun i => by positivity
    calc
      ((n / m).divisors.card : ℝ) / m = (S.card : ℝ) * ((1 : ℝ) / m) := by rw [hS_card]; ring
      _ = ∑ _i ∈ S, ((1 : ℝ) / m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1) := Finset.sum_le_sum hterm_ge
      _ ≤ G n := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hterm_nonneg i)
  · -- Upper bound: G n ≤ τ(n) since each term d_i / d_{i+1} ≤ 1
    unfold G
    have hterm_le : ∀ i : Fin (n.divisors.card - 1),
        (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1) ≤ 1 := by
      intro i
      have hlt : Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) (i + 1) := hnth_lt i
      have hpos : (0 : ℝ) < (Nat.nth (· ∣ n) (i + 1) : ℝ) :=
        Nat.cast_pos.mpr (hnth_pos (i + 1) (by omega))
      rw [div_le_one hpos]
      exact_mod_cast le_of_lt hlt
    calc
      ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)
          ≤ ∑ _i : Fin (n.divisors.card - 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm_le i
      _ = ((n.divisors.card - 1 : ℕ) : ℝ) := by simp
      _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast Nat.sub_le _ 1

end Erdos673
