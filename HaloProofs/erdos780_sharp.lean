import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos780

theorem erdos_780.variants.sharp (k r t : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ∃ c : {e : Finset (Fin (k * r - 1 + (t - 1) * (k - 1))) // e.card = r} → Fin t,
      ¬ ∃ (i : Fin t) (e : Fin k → {e : Finset (Fin (k * r - 1 + (t - 1) * (k - 1))) //
          e.card = r}), (∀ j, c (e j) = i) ∧ Pairwise fun a b ↦ Disjoint (e a).1 (e b).1 := by
  let N := k * r - 1 + (t - 1) * (k - 1)
  let B0 := k * r - 1
  -- Case k = 1: N = r - 1, so NO r-subset of Fin (r - 1) even exists!
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨fun _ => ⟨0, ht⟩, ?_⟩
    rintro ⟨_, e, _, _⟩
    have hle := Finset.card_le_univ (e ⟨0, by decide⟩).1
    rw [(e ⟨0, by decide⟩).2, Fintype.card_fin] at hle
    have : 1 * r - 1 + (t - 1) * (1 - 1) = r - 1 := by omega
    omega
  · have hk2 : 2 ≤ k := by omega
    have hkm1 : 0 < k - 1 := by omega
    -- Color each r-subset e by 0 if all elements < B0, else 1 + (max'(e) - B0) / (k - 1)
    let colorFn : {e : Finset (Fin N) // e.card = r} → Fin t := fun s =>
      let hne : s.1.Nonempty := Finset.card_pos.mp (by rw [s.2]; omega)
      let mx : Fin N := s.1.max' hne
      if hlt : mx.1 < B0 then
        ⟨0, ht⟩
      else
        ⟨1 + (mx.1 - B0) / (k - 1), by
          have hmx : mx.1 < N := mx.isLt
          have hdiv : (mx.1 - B0) / (k - 1) < t - 1 := by
            rw [Nat.div_lt_iff_lt_mul hkm1]
            change mx.1 - B0 < (t - 1) * (k - 1)
            omega
          omega⟩
    refine ⟨colorFn, ?_⟩
    rintro ⟨i, e, hcol, hdisj⟩
    by_cases hi0 : i.1 = 0
    · -- All k disjoint r-subsets lie strictly inside {x : Fin N | x.1 < B0}
      let U : Finset (Fin N) := Finset.univ.biUnion (fun j : Fin k => (e j).1)
      have hcardU : U.card = k * r := by
        rw [Finset.card_biUnion]
        · calc
            ∑ j : Fin k, (e j).1.card = ∑ _j : Fin k, r := Finset.sum_congr rfl fun j _ => (e j).2
            _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
        · intro a _ b _ hab
          exact hdisj hab
      have hsub : U ⊆ Finset.univ.filter (fun x : Fin N => x.1 < B0) := by
        intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨j, _, hxj⟩ := hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ x, ?_⟩
        have hjc := hcol j
        have hne : (e j).1.Nonempty := Finset.card_pos.mp (by rw [(e j).2]; omega)
        let mx := (e j).1.max' hne
        have hle_mx : x.1 ≤ mx.1 := Finset.le_max' (e j).1 x hxj
        have hmx_lt : mx.1 < B0 := by
          by_contra hge
          have hval : (colorFn (e j)).1 = 1 + (mx.1 - B0) / (k - 1) := by
            dsimp only [colorFn]
            split_ifs with h
            · exact absurd h hge
            · rfl
          have hval0 : (colorFn (e j)).1 = 0 := by rw [hjc, hi0]
          have hcontra : 1 + (mx.1 - B0) / (k - 1) = 0 := hval.symm.trans hval0
          exact Nat.succ_ne_zero ((mx.1 - B0) / (k - 1)) (by rw [Nat.add_comm] at hcontra; exact hcontra)
        exact Nat.lt_of_le_of_lt hle_mx hmx_lt
      have hfilter_card : (Finset.univ.filter (fun x : Fin N => x.1 < B0)).card ≤ B0 := by
        have hinj : ∀ a ∈ Finset.univ.filter (fun x : Fin N => x.1 < B0),
            ∀ b ∈ Finset.univ.filter (fun x : Fin N => x.1 < B0),
            a.1 = b.1 → a = b := fun a _ b _ h => Fin.ext h
        have h1 := Finset.card_image_of_injOn (f := fun x : Fin N => x.1) hinj
        have h2 : (Finset.univ.filter (fun x : Fin N => x.1 < B0)).image (fun x : Fin N => x.1) ⊆ Finset.range B0 := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          rw [Finset.mem_filter] at hx
          exact Finset.mem_range.mpr hx.2
        have h3 := Finset.card_le_card h2
        rw [h1, Finset.card_range] at h3
        exact h3
      have hle := Finset.card_le_card hsub
      have hkr_pos : 1 ≤ k * r := Nat.mul_pos hk hr
      omega
    · -- Color i >= 1: every (e j) has its maximum element inside the block B_i of size k - 1
      let mxFn : Fin k → Fin N := fun j =>
        (e j).1.max' (Finset.card_pos.mp (by rw [(e j).2]; omega))
      have hmx_mem : ∀ j : Fin k, mxFn j ∈ (e j).1 := fun j =>
        Finset.max'_mem (e j).1 _
      have hmx_inj : Function.Injective mxFn := by
        intro a b hab
        by_contra hne
        have hd := hdisj hne
        exact Finset.disjoint_left.mp hd (hmx_mem a) (hab ▸ hmx_mem b)
      let lo := B0 + (i.1 - 1) * (k - 1)
      let hi := B0 + i.1 * (k - 1)
      have hmx_range : ∀ j : Fin k, (mxFn j).1 ∈ Finset.Ico lo hi := by
        intro j
        have hjc := hcol j
        have hge : ¬ (mxFn j).1 < B0 := by
          intro hlt
          have hval : (colorFn (e j)).1 = 0 := by
            dsimp only [colorFn, mxFn] at hlt ⊢
            split_ifs with h
            · rfl
            · exact absurd hlt h
          have hvali : (colorFn (e j)).1 = i.1 := by rw [hjc]
          have hcontra : 0 = i.1 := hval.symm.trans hvali
          omega
        have hdiv : 1 + ((mxFn j).1 - B0) / (k - 1) = i.1 := by
          have hval : (colorFn (e j)).1 = 1 + ((mxFn j).1 - B0) / (k - 1) := by
            dsimp only [colorFn, mxFn] at hge ⊢
            split_ifs with h
            · exact absurd h hge
            · rfl
          exact hval.symm.trans (congrArg Fin.val hjc)
        have hq : ((mxFn j).1 - B0) / (k - 1) = i.1 - 1 := by omega
        have hlo : (i.1 - 1) * (k - 1) ≤ (mxFn j).1 - B0 := by
          rw [← hq, mul_comm]
          exact Nat.mul_div_le _ _
        have hhi : (mxFn j).1 - B0 < i.1 * (k - 1) := by
          have h1 : (mxFn j).1 - B0 < (k - 1) * (((mxFn j).1 - B0) / (k - 1) + 1) :=
            Nat.lt_mul_div_succ _ hkm1
          have h2 : ((mxFn j).1 - B0) / (k - 1) + 1 = i.1 := by omega
          rw [h2, mul_comm] at h1
          exact h1
        rw [Finset.mem_Ico]
        omega
      have hcard_img : (Finset.univ.image (fun j : Fin k => (mxFn j).1)).card = k := by
        rw [Finset.card_image_of_injective _ (fun a b h => hmx_inj (Fin.ext h)), Finset.card_univ, Fintype.card_fin]
      have hsub : Finset.univ.image (fun j : Fin k => (mxFn j).1) ⊆ Finset.Ico lo hi := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨j, _, rfl⟩ := hy
        exact hmx_range j
      have hle := Finset.card_le_card hsub
      rw [hcard_img, Nat.card_Ico] at hle
      have hspan : hi - lo = k - 1 := by
        change B0 + i.1 * (k - 1) - (B0 + (i.1 - 1) * (k - 1)) = k - 1
        have hmul : i.1 * (k - 1) = (i.1 - 1) * (k - 1) + (k - 1) := by
          have : i.1 = (i.1 - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mul, Nat.one_mul]
        omega
      omega

end Erdos780
