import Boundary.Structural
import Boundary.Realize
import Boundary.Arithmetic

namespace Boundary
open Finset

/-- If no colour total is a possible root product, then any monochromatic
cut would have to reuse a colour from one side. Near the maximum palette
size this forces both sides to have maximum palettes and hence binary
realisations. -/
theorem no_cut {c : ℕ → ℕ → ℕ} {s : Finset ℕ} (hg : Good c s)
    (hk : s.card ≤ (palette c s).card + 2) (fail : ¬ Model s.card (mass c s))
    (hm : ∀ i x y : ℕ, 0 < x → 0 < y → x+y = s.card → mass c s i ≠ 2*(x*y)) :
    ∀ a b : Finset ℕ, a.Nonempty → b.Nonempty → Disjoint a b → a ∪ b = s →
      ∀ i : ℕ, ¬ (∀ x ∈ a, ∀ y ∈ b, c x y = i) := by
  rintro a b ha hb hd rfl i cut
  have hc : ∀ x ∈ a, ∀ y ∈ b, c x y = i ∧ c y x = i := by
    intro x hx y hy
    exact ⟨cut x hx y hy,
      (hg.1 y (mem_union_right _ hy) x (mem_union_left _ hx)).trans (cut x hx y hy)⟩
  have sizes := card_union_of_disjoint hd
  have extra := hm i _ _ (card_pos.mpr ha) (card_pos.mpr hb) sizes.symm
  rw [mass_union hd hc, if_pos rfl] at extra
  have sub : palette c (a ∪ b) ⊆ palette c a ∪ palette c b := by
    intro j hj
    rw [mem_union, mem_iff_mass, mem_iff_mass]
    by_cases hij : i = j
    · subst j
      omega
    · rw [mem_iff_mass, mass_union hd hc, if_neg hij] at hj
      omega
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have ga : Good c a := hg.restrict subset_union_left
  have gb : Good c b := hg.restrict subset_union_right
  have ca := color_bound ga ha
  have cb := color_bound gb hb
  obtain ⟨p, pa, hp⟩ := structural ga ha (by omega)
  obtain ⟨q, pb, hq⟩ := structural gb hb (by omega)
  exact fail (to_model (.join i hd hc (binary_of_zero pa ga (by omega))
    (binary_of_zero pb gb (by omega))))

end Boundary
