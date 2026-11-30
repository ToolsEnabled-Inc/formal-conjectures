import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Erdos295

private lemma egyptian_greedy :
    ∀ a : ℕ, ∀ b M : ℕ, 0 < a → a ≤ b → a * M < b →
      ∃ s : Finset ℕ, (∀ d ∈ s, M < d) ∧ ∑ d ∈ s, (1 : ℚ) / d = (a : ℚ) / b := by
  intro a
  refine Nat.strongRecOn a ?_
  intro a ih b M ha hab haM
  set m : ℕ := (b + a - 1) / a
  have hm_gt_M : M < m := by
    have h1 : a * (M + 1) ≤ b + a - 1 := by
      have : a * (M + 1) = a * M + a := by ring
      omega
    have h2 : M + 1 ≤ m := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact h1)
    omega
  have hm_pos : 0 < m := by omega
  have hb_le_am : b ≤ a * m := by
    have hdiv : a * m + (b + a - 1) % a = b + a - 1 := Nat.div_add_mod (b + a - 1) a
    have hmod := Nat.mod_lt (b + a - 1) ha
    omega
  have ham_le : a * m ≤ b + a - 1 := Nat.mul_div_le (b + a - 1) a
  by_cases heq : a * m = b
  · refine ⟨{m}, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_singleton] at hd
      exact hd ▸ hm_gt_M
    · rw [Finset.sum_singleton]
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
      have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : (a : ℚ) * (m : ℚ) = (b : ℚ) := by exact_mod_cast heq
      field_simp
      linarith
  · have hb_lt_am : b < a * m := by omega
    set a' : ℕ := a * m - b
    set b' : ℕ := b * m
    have ha'_pos : 0 < a' := by omega
    have ha'_lt : a' < a := by omega
    have ha'_le_b' : a' ≤ b' := by
      have hb_le_bm : b ≤ b * m := Nat.le_mul_of_pos_right b hm_pos
      omega
    have ha'm_lt_b' : a' * m < b' := by
      have ha'_lt_b : a' < b := by omega
      exact Nat.mul_lt_mul_of_pos_right ha'_lt_b hm_pos
    obtain ⟨s', hs'_gt, hs'_sum⟩ := ih a' ha'_lt b' m ha'_pos ha'_le_b' ha'm_lt_b'
    have hm_not_mem : m ∉ s' := fun hmem => lt_irrefl m (hs'_gt m hmem)
    refine ⟨insert m s', ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_insert] at hd
      rcases hd with rfl | hds
      · exact hm_gt_M
      · exact lt_trans hm_gt_M (hs'_gt d hds)
    · rw [Finset.sum_insert hm_not_mem, hs'_sum]
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
      have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb'_cast : (b' : ℚ) = (b : ℚ) * (m : ℚ) := by exact_mod_cast rfl
      have ha'_cast : (a' : ℚ) = (a : ℚ) * (m : ℚ) - (b : ℚ) := by
        have h1 : a' + b = a * m := Nat.sub_add_cancel hb_le_am
        have h2 : (a' : ℚ) + (b : ℚ) = (a : ℚ) * (m : ℚ) := by exact_mod_cast h1
        linarith
      rw [ha'_cast, hb'_cast]
      field_simp
      ring

private lemma harmonic_block_ge_half (M : ℕ) (hM : 0 < M) :
    (1 : ℚ) / 2 ≤ ∑ j ∈ Finset.Ico M (2 * M), (1 : ℚ) / j := by
  have hterm : ∀ j ∈ Finset.Ico M (2 * M), (1 : ℚ) / (2 * M : ℕ) ≤ (1 : ℚ) / j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_pos : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr (by omega)
    have h2M_pos : (0 : ℚ) < ((2 * M : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ h2M_pos hj_pos, one_mul, one_mul]
    exact_mod_cast le_of_lt hj.2
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, show 2 * M - M = M by omega, nsmul_eq_mul] at hsum
  have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
  have heq : (M : ℚ) * ((1 : ℚ) / ((2 * M : ℕ) : ℚ)) = (1 : ℚ) / 2 := by
    push_cast
    field_simp
  rwa [heq] at hsum

private lemma exists_finset_sum_one_rat (N : ℕ) :
    ∃ s : Finset ℕ, (∀ d ∈ s, N ≤ d) ∧ ∑ d ∈ s, (1 : ℚ) / d = 1 := by
  set N' : ℕ := max N 2
  have hN_le : N ≤ N' := le_max_left N 2
  have h2_le : 2 ≤ N' := le_max_right N 2
  have hex : ∃ K : ℕ, N' ≤ K ∧ (1 : ℚ) ≤ ∑ j ∈ Finset.Ico N' K, (1 : ℚ) / j := by
    refine ⟨4 * N', by omega, ?_⟩
    have hsplit : Finset.Ico N' (4 * N') = Finset.Ico N' (2 * N') ∪ Finset.Ico (2 * N') (4 * N') := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico N' (2 * N')) (Finset.Ico (2 * N') (4 * N')) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      rw [Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 := harmonic_block_ge_half N' (by omega)
    have h2 := harmonic_block_ge_half (2 * N') (by omega)
    rw [show 2 * (2 * N') = 4 * N' by omega] at h2
    linarith
  classical
  set K := Nat.find hex
  have hK_spec : N' ≤ K ∧ (1 : ℚ) ≤ ∑ j ∈ Finset.Ico N' K, (1 : ℚ) / j := Nat.find_spec hex
  have hK_gt : N' < K := by
    by_contra hle
    have hKN : K = N' := by omega
    have h0 := hK_spec.2
    rw [hKN, Finset.Ico_self, Finset.sum_empty] at h0
    linarith
  set M := K - 1
  have hN'_le_M : N' ≤ M := by omega
  have hM_lt_K : M < K := by omega
  have hS_lt : ∑ j ∈ Finset.Ico N' M, (1 : ℚ) / j < 1 := by
    by_contra hge
    push_neg at hge
    exact Nat.find_min hex hM_lt_K ⟨hN'_le_M, hge⟩
  have hIco_succ : Finset.Ico N' K = insert M (Finset.Ico N' M) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hM_not_mem : M ∉ Finset.Ico N' M := by
    simp only [Finset.mem_Ico]
    omega
  have hS_add : (1 : ℚ) ≤ ∑ j ∈ Finset.Ico N' M, (1 : ℚ) / j + (1 : ℚ) / M := by
    have h1 := hK_spec.2
    rw [hIco_succ, Finset.sum_insert hM_not_mem, add_comm] at h1
    exact h1
  by_cases heq : ∑ j ∈ Finset.Ico N' M, (1 : ℚ) / j + (1 : ℚ) / M = 1
  · refine ⟨Finset.Ico N' K, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_Ico] at hd
      omega
    · rw [hIco_succ, Finset.sum_insert hM_not_mem, add_comm]
      exact heq
  · set q : ℚ := 1 - ∑ j ∈ Finset.Ico N' M, (1 : ℚ) / j
    have hq_pos : 0 < q := by dsimp only [q]; linarith
    have hq_lt_invM : q < (1 : ℚ) / M := by
      dsimp only [q]
      have : (1 : ℚ) < ∑ j ∈ Finset.Ico N' M, (1 : ℚ) / j + (1 : ℚ) / M :=
        lt_of_le_of_ne hS_add (Ne.symm heq)
      linarith
    have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    set a : ℕ := q.num.toNat
    set b : ℕ := q.den
    have ha_cast : (a : ℚ) = (q.num : ℚ) := by
      have : (a : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hq_num_pos)
      exact_mod_cast this
    have hq_eq : q = (a : ℚ) / b := by
      rw [ha_cast]
      exact q.num_div_den.symm
    have ha_pos : 0 < a := by
      have : (0 : ℤ) < (a : ℤ) := by rw [Int.toNat_of_nonneg (le_of_lt hq_num_pos)]; exact hq_num_pos
      omega
    have hb_pos : 0 < b := q.pos
    have haM_lt_b : a * M < b := by
      have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (by omega)
      have hb_qpos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb_pos
      have h1 : (a : ℚ) / b < (1 : ℚ) / M := hq_eq ▸ hq_lt_invM
      rw [div_lt_div_iff₀ hb_qpos hM_pos, one_mul] at h1
      exact_mod_cast h1
    have ha_le_b : a ≤ b := by
      have hM_ge1 : 1 ≤ M := by omega
      have h1 : a * 1 ≤ a * M := Nat.mul_le_mul_left a hM_ge1
      omega
    obtain ⟨s', hs'_gt, hs'_sum⟩ := egyptian_greedy a b M ha_pos ha_le_b haM_lt_b
    have hdisj : Disjoint (Finset.Ico N' M) s' := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      rw [Finset.mem_Ico] at h1
      have := hs'_gt d h2
      omega
    refine ⟨Finset.Ico N' M ∪ s', ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_union] at hd
      rcases hd with h1 | h2
      · rw [Finset.mem_Ico] at h1; omega
      · have := hs'_gt d h2; omega
    · rw [Finset.sum_union hdisj, hs'_sum, ← hq_eq]
      dsimp only [q]
      ring

lemma exists_k (N : ℕ) : ∃ (k : ℕ) (n : Fin k → ℕ),
    (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1 := by
  obtain ⟨s, hs_ge, hs_sum⟩ := exists_finset_sum_one_rat N
  refine ⟨s.card, fun i => s.orderEmbOfFin rfl i, ?_, ?_, ?_⟩
  · intro i
    exact hs_ge _ (s.orderEmbOfFin_mem rfl i)
  · exact (s.orderEmbOfFin rfl).strictMono
  · have hsum_rat : ∑ i : Fin s.card, (1 : ℚ) / (s.orderEmbOfFin rfl i : ℕ) = 1 := by
      calc ∑ i : Fin s.card, (1 : ℚ) / (s.orderEmbOfFin rfl i : ℕ)
          = ∑ d ∈ s, (1 : ℚ) / d := by
            refine Finset.sum_nbij (fun i : Fin s.card => s.orderEmbOfFin rfl i) ?_ ?_ ?_ ?_
            · intro i _; exact s.orderEmbOfFin_mem rfl i
            · intro i _ j _ hij; exact (s.orderEmbOfFin rfl).injective hij
            · intro d hd
              rw [Finset.mem_coe] at hd
              obtain ⟨i, hi⟩ := (s.orderIsoOfFin rfl).surjective ⟨d, hd⟩
              exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), congrArg Subtype.val hi⟩
            · intro i _; rfl
        _ = 1 := hs_sum
    have hcast := congrArg (Rat.castHom ℝ) hsum_rat
    simpa only [map_sum, map_div₀, map_one, map_natCast] using hcast

end Erdos295
