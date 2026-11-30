/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adapted from the Formal Conjectures statement for a standalone comparison.
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Prod

public section

namespace Erdos83

/-- The strict-majority family attains the stated size and is pairwise 2-intersecting. -/
theorem erdos_83.variants.extremal (n : ℕ) :
    ∃ F : Finset (Finset (Fin (4 * n))), (∀ A ∈ F, A.card = 2 * n) ∧
      (∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A ∩ B).card) ∧
      F.card = ((4 * n).choose (2 * n) - (2 * n).choose n ^ 2) / 2 := by
  let L : Finset (Fin (4 * n)) := Finset.univ.filter (fun x : Fin (4 * n) => x.1 < 2 * n)
  let R : Finset (Fin (4 * n)) := Lᶜ
  have hL_card : L.card = 2 * n := by
    have hinj : ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a = b := fun a _ b _ h => Fin.ext h
    have himg : L.image (fun x : Fin (4 * n) => x.1) = Finset.range (2 * n) := by
      ext y
      simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
  have hR_card : R.card = 2 * n := by
    have hc := Finset.card_compl_add_card L
    rw [Fintype.card_fin, hL_card] at hc
    change Lᶜ.card = 2 * n
    omega
  let All2n : Finset (Finset (Fin (4 * n))) := (Finset.univ : Finset (Fin (4 * n))).powersetCard (2 * n)
  let F : Finset (Finset (Fin (4 * n))) := All2n.filter (fun A => n < (A ∩ L).card)
  let M : Finset (Finset (Fin (4 * n))) := All2n.filter (fun A => (A ∩ L).card = n)
  let G : Finset (Finset (Fin (4 * n))) := All2n.filter (fun A => (A ∩ L).card < n)
  refine ⟨F, ?_, ?_, ?_⟩
  · -- 1. Every A ∈ F has card 2 * n
    intro A hA
    rw [Finset.mem_filter] at hA
    exact (Finset.mem_powersetCard.mp hA.1).2
  · -- 2. Any A, B ∈ F intersect in at least 2 elements (within L)
    intro A hA B hB
    rw [Finset.mem_filter] at hA hB
    have h1 := Finset.card_union_add_card_inter (A ∩ L) (B ∩ L)
    have hunion_le : ((A ∩ L) ∪ (B ∩ L)).card ≤ 2 * n := by
      rw [← hL_card]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hinter_le : ((A ∩ L) ∩ (B ∩ L)).card ≤ (A ∩ B).card := by
      refine Finset.card_le_card ?_
      intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hx.1.1, hx.2.1⟩
    omega
  · -- 3. Exact cardinality F.card = ((4n).choose (2n) - (2n).choose n ^ 2) / 2
    have hAll_card : All2n.card = (4 * n).choose (2 * n) := by
      simp only [All2n, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcompl_inter : ∀ A : Finset (Fin (4 * n)), (A ∩ L).card + (Aᶜ ∩ L).card = 2 * n := by
      intro A
      have hd : Disjoint (A ∩ L) (Aᶜ ∩ L) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_inter] at hx1 hx2
        exact (Finset.mem_compl.mp hx2.1) hx1.1
      have hu : (A ∩ L) ∪ (Aᶜ ∩ L) = L := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        tauto
      rw [← Finset.card_union_of_disjoint hd, hu, hL_card]
    have hFG : F.card = G.card := by
      refine Finset.card_bij (fun A _ => Aᶜ) ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_filter] at hA ⊢
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hc := Finset.card_compl_add_card A
          rw [Fintype.card_fin, (Finset.mem_powersetCard.mp hA.1).2] at hc
          omega
        · have hci := hcompl_inter A
          omega
      · intro A _ B _ h
        exact compl_injective h
      · intro B hB
        rw [Finset.mem_filter] at hB
        refine ⟨Bᶜ, ?_, compl_compl B⟩
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hc := Finset.card_compl_add_card B
          rw [Fintype.card_fin, (Finset.mem_powersetCard.mp hB.1).2] at hc
          omega
        · have hci := hcompl_inter B
          omega
    have hM_card : M.card = (2 * n).choose n ^ 2 := by
      have hbij : (L.powersetCard n ×ˢ R.powersetCard n).card = M.card := by
        refine Finset.card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
        · rintro ⟨X, Y⟩ hXY
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hXY
          have hdXY : Disjoint X Y :=
            Disjoint.mono hXY.1.1 hXY.2.1 disjoint_compl_right
          have hYL : Y ∩ L = ∅ := by
            ext x
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hxY hxL
            exact (Finset.mem_compl.mp (hXY.2.1 hxY)) hxL
          have hinterL : (X ∪ Y) ∩ L = X := by
            rw [Finset.union_inter_distrib_right, hYL, Finset.union_empty,
              Finset.inter_eq_left.mpr hXY.1.1]
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdXY, hXY.1.2, hXY.2.2]; omega
          · rw [hinterL, hXY.1.2]
        · rintro ⟨X1, Y1⟩ h1 ⟨X2, Y2⟩ h2 heq
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at h1 h2
          have hX : X1 = X2 := by
            have h1L : (X1 ∪ Y1) ∩ L = X1 := by
              ext x; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hx | hy, hxL⟩
                · exact hx
                · exfalso; exact (Finset.mem_compl.mp (h1.2.1 hy)) hxL
              · intro hx; exact ⟨Or.inl hx, h1.1.1 hx⟩
            have h2L : (X2 ∪ Y2) ∩ L = X2 := by
              ext x; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hx | hy, hxL⟩
                · exact hx
                · exfalso; exact (Finset.mem_compl.mp (h2.2.1 hy)) hxL
              · intro hx; exact ⟨Or.inl hx, h2.1.1 hx⟩
            rw [← h1L, ← h2L, heq]
          have hY : Y1 = Y2 := by
            have h1R : (X1 ∪ Y1) ∩ R = Y1 := by
              ext x; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hx | hy, hxR⟩
                · exfalso; exact (Finset.mem_compl.mp hxR) (h1.1.1 hx)
                · exact hy
              · intro hy; exact ⟨Or.inr hy, h1.2.1 hy⟩
            have h2R : (X2 ∪ Y2) ∩ R = Y2 := by
              ext x; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hx | hy, hxR⟩
                · exfalso; exact (Finset.mem_compl.mp hxR) (h2.1.1 hx)
                · exact hy
              · intro hy; exact ⟨Or.inr hy, h2.2.1 hy⟩
            rw [← h1R, ← h2R, heq]
          exact Prod.ext hX hY
        · intro A hA
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
          have hA_split : (A ∩ L) ∪ (A ∩ R) = A := by
            ext x; simp only [R, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
          have hd : Disjoint (A ∩ L) (A ∩ R) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rw [Finset.mem_inter] at hx1 hx2
            exact (Finset.mem_compl.mp hx2.2) hx1.2
          have hAR_card : (A ∩ R).card = n := by
            have hc := Finset.card_union_of_disjoint hd
            rw [hA_split, hA.1.2, hA.2] at hc
            omega
          refine ⟨(A ∩ L, A ∩ R), ?_, hA_split⟩
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
          exact ⟨⟨Finset.inter_subset_right, hA.2⟩, ⟨Finset.inter_subset_right, hAR_card⟩⟩
      rw [← hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        hL_card, hR_card, sq]
    have hdisjFM : Disjoint F M := by
      rw [Finset.disjoint_left]
      intro A hAF hAM
      rw [Finset.mem_filter] at hAF hAM
      omega
    have hdisjFMG : Disjoint (F ∪ M) G := by
      rw [Finset.disjoint_left]
      intro A hAFM hAG
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hAFM
      rw [Finset.mem_filter] at hAG
      omega
    have hunionAll : (F ∪ M) ∪ G = All2n := by
      ext A
      simp only [F, M, G, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy (A ∩ L).card n with hlt | heq | hgt
        · exact Or.inr ⟨h, hlt⟩
        · exact Or.inl (Or.inr ⟨h, heq⟩)
        · exact Or.inl (Or.inl ⟨h, hgt⟩)
    have htot : F.card + M.card + G.card = All2n.card := by
      rw [← hunionAll, Finset.card_union_of_disjoint hdisjFMG, Finset.card_union_of_disjoint hdisjFM]
    rw [hFG, hM_card, hAll_card] at htot
    omega

end Erdos83
