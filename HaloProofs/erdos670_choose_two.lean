import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith

namespace Erdos670

def HasSeparatedDistances {X : Type*} [MetricSpace X] (A : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A, a ≠ b → c ≠ e → s(a, b) ≠ s(c, e) →
    1 ≤ |dist a b - dist c e|

private lemma separated_finset_card_le (D : Finset ℝ)
    (hpos : ∀ x ∈ D, 1 ≤ x)
    (hsep : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 1 ≤ |x - y|)
    (M : ℝ) (hM : ∀ x ∈ D, x ≤ M) (hM0 : 0 ≤ M) :
    (D.card : ℝ) ≤ M := by
  induction hn : D.card generalizing D M with
  | zero =>
    simpa using hM0
  | succ k ih =>
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    set m := D.max' hne
    have hm_mem : m ∈ D := Finset.max'_mem D hne
    have hm_le_M : m ≤ M := hM m hm_mem
    have hm_ge1 : 1 ≤ m := hpos m hm_mem
    have hcard_erase : (D.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hn]
      omega
    have hbound_erase : ∀ x ∈ D.erase m, x ≤ m - 1 := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have hx_le : x ≤ m := Finset.le_max' D x hx.2
      have h1 : 1 ≤ |m - x| := hsep m hm_mem x hx.2 (Ne.symm hx.1)
      rw [abs_of_nonneg (sub_nonneg.mpr hx_le)] at h1
      linarith
    have hih := ih (D.erase m)
      (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
      (fun x hx y hy hxy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
      (m - 1) hbound_erase (by linarith) hcard_erase
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

theorem erdos_670.variants.choose_two (d : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hA : HasSeparatedDistances A) (hn : A.card ≠ 2) :
    (A.card.choose 2 : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) := by
  by_cases hlt3 : A.card < 3
  · have h01 : A.card = 0 ∨ A.card = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0]; simp [Metric.diam_nonneg]
    · rw [h1]; simp [Metric.diam_nonneg]
  · have hge3 : 3 ≤ A.card := by omega
    -- Step 1: Every pairwise distance between distinct points of A is ≥ 1
    have hdist_ge1 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ dist a b := by
      intro a ha b hb hab
      have hcard_rem : 1 ≤ ((A.erase a).erase b).card := by
        have h1 : (A.erase a).card = A.card - 1 := Finset.card_erase_of_mem ha
        have hb' : b ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
        have h2 : ((A.erase a).erase b).card = (A.erase a).card - 1 := Finset.card_erase_of_mem hb'
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard_rem
      rw [Finset.mem_erase, Finset.mem_erase] at hc
      have hcb : c ≠ b := hc.1
      have hca : c ≠ a := hc.2.1
      have hcA : c ∈ A := hc.2.2
      have hsym_ne : s(a, c) ≠ s(b, c) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hab h1
        · exact hca h1.symm
      have hsep := hA a ha c hcA b hb c hcA (Ne.symm hca) (Ne.symm hcb) hsym_ne
      have htri : |dist a c - dist b c| ≤ dist a b := abs_dist_sub_le a b c
      linarith
    -- Step 2: Map each 2-element subset p ∈ A.powersetCard 2 to its pair distance
    classical
    let P := A.powersetCard 2
    have hpair_ex : ∀ p ∈ P, ∃ a b, a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ p = {a, b} := by
      intro p hp
      rw [Finset.mem_powersetCard] at hp
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp.2
      exact ⟨a, b, hp.1 (Finset.mem_insert_self a {b}),
        hp.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), hab, rfl⟩
    let pairDist : P → ℝ := fun p =>
      let a := (hpair_ex p.1 p.2).choose
      let b := (hpair_ex p.1 p.2).choose_spec.choose
      dist a b
    have hpair_spec : ∀ p : P, ∃ a b, a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ p.1 = {a, b} ∧ pairDist p = dist a b := by
      intro p
      exact ⟨(hpair_ex p.1 p.2).choose, (hpair_ex p.1 p.2).choose_spec.choose,
        (hpair_ex p.1 p.2).choose_spec.choose_spec.1,
        (hpair_ex p.1 p.2).choose_spec.choose_spec.2.1,
        (hpair_ex p.1 p.2).choose_spec.choose_spec.2.2.1,
        (hpair_ex p.1 p.2).choose_spec.choose_spec.2.2.2,
        rfl⟩
    have hpair_sep : ∀ p q : P, p ≠ q → 1 ≤ |pairDist p - pairDist q| := by
      intro p q hpq
      obtain ⟨a, b, ha, hb, hab, hp_eq, hdp⟩ := hpair_spec p
      obtain ⟨c, e, hc, he, hce, hq_eq, hdq⟩ := hpair_spec q
      rw [hdp, hdq]
      refine hA a ha b hb c hc e he hab hce ?_
      intro hsym
      apply hpq
      apply Subtype.ext
      rw [hp_eq, hq_eq]
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Finset.pair_comm a b
    have hpair_inj : Function.Injective pairDist := by
      intro p q heq
      by_contra hne
      have h1 := hpair_sep p q hne
      rw [heq, sub_self, abs_zero] at h1
      linarith
    let D : Finset ℝ := P.attach.image pairDist
    have hD_card : D.card = A.card.choose 2 := by
      rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_attach, Finset.card_powersetCard]
    have hD_pos : ∀ x ∈ D, 1 ≤ x := by
      intro x hx
      simp only [D, Finset.mem_image, Finset.mem_attach, true_and] at hx
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨a, b, ha, hb, hab, _, hdp⟩ := hpair_spec p
      rw [hdp]
      exact hdist_ge1 a ha b hb hab
    have hD_sep : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 1 ≤ |x - y| := by
      intro x hx y hy hxy
      simp only [D, Finset.mem_image, Finset.mem_attach, true_and] at hx hy
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact hpair_sep p q (fun hpq => hxy (congrArg pairDist hpq))
    have hD_le : ∀ x ∈ D, x ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x hx
      simp only [D, Finset.mem_image, Finset.mem_attach, true_and] at hx
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨a, b, ha, hb, _, _, hdp⟩ := hpair_spec p
      rw [hdp]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ha hb
    have hbound := separated_finset_card_le D hD_pos hD_sep
      (Metric.diam (A : Set (EuclideanSpace ℝ (Fin d)))) hD_le Metric.diam_nonneg
    rwa [hD_card] at hbound

end Erdos670
