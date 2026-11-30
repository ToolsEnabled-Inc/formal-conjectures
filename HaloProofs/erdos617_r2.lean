import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring

namespace Erdos617

private def slopeColor (p : ℕ) [Fact p.Prime] (u v : ZMod p × ZMod p) : Fin p :=
  if u.1 = v.1 then ⟨0, (Fact.out : p.Prime).pos⟩
  else ⟨((v.2 - u.2) * (v.1 - u.1)⁻¹).val, ZMod.val_lt _⟩

private lemma slopeColor_symm (p : ℕ) [Fact p.Prime] (u v : ZMod p × ZMod p) :
    slopeColor p u v = slopeColor p v u := by
  unfold slopeColor
  by_cases h : u.1 = v.1
  · simp [h]
  · have h' : v.1 ≠ u.1 := Ne.symm h
    simp only [h, h', ↓reduceIte]
    have heq : (v.2 - u.2) * (v.1 - u.1)⁻¹ = (u.2 - v.2) * (u.1 - v.1)⁻¹ := by
      rw [← neg_sub u.2 v.2, ← neg_sub u.1 v.1, inv_neg, mul_neg, neg_mul, neg_neg]
    exact Fin.ext (congrArg ZMod.val heq)

theorem erdos_617.variants.r2 :
    {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = r^2 ∧
      ∃ (coloring : Sym2 V → Fin r),
        ∀ (S : Finset V), S.card = r + 1 →
          ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k}.Infinite := by
  refine Nat.infinite_setOf_prime.mono ?_
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨ZMod p × ZMod p, inferInstance, inferInstance, ?_, ?_⟩
  · rw [Fintype.card_prod, ZMod.card, sq]
  · let col : Sym2 (ZMod p × ZMod p) → Fin p :=
      Sym2.lift ⟨slopeColor p, slopeColor_symm p⟩
    refine ⟨col, ?_⟩
    intro S hS k
    let m : ZMod p := (k.val : ZMod p)
    let f : ZMod p × ZMod p → ZMod p := fun x => x.2 - m * x.1
    have hcard : (Finset.univ : Finset (ZMod p)).card < S.card := by
      rw [Finset.card_univ, ZMod.card, hS]
      exact Nat.lt_succ_self p
    obtain ⟨u, hu, v, hv, huv, hfu⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun x _ => Finset.mem_univ (f x))
    refine ⟨u, hu, v, hv, huv, ?_⟩
    show slopeColor p u v = k
    have hx : u.1 ≠ v.1 := by
      intro hx
      have hy : u.2 = v.2 := by
        have h1 : u.2 - m * u.1 = v.2 - m * v.1 := hfu
        rw [hx] at h1
        exact sub_left_inj.mp h1
      exact huv (Prod.ext hx hy)
    unfold slopeColor
    simp only [hx, ↓reduceIte]
    have hdiff_ne : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hmul : v.2 - u.2 = m * (v.1 - u.1) := by
      have h1 : u.2 - m * u.1 = v.2 - m * v.1 := hfu
      calc
        v.2 - u.2 = (v.2 - m * v.1) - (u.2 - m * u.1) + m * (v.1 - u.1) := by ring
        _ = 0 + m * (v.1 - u.1) := by rw [h1, sub_self]
        _ = m * (v.1 - u.1) := zero_add _
    have hslope : (v.2 - u.2) * (v.1 - u.1)⁻¹ = m := by
      rw [hmul, mul_assoc, mul_inv_cancel₀ hdiff_ne, mul_one]
    apply Fin.ext
    show ((v.2 - u.2) * (v.1 - u.1)⁻¹).val = k.val
    rw [hslope]
    exact ZMod.val_natCast_of_lt k.isLt

end Erdos617
