import Boundary.Primitive
import Boundary.Plan

/-! Compression of a homogeneous block. The palette bound and the
decomposition near equality are proved in a single induction. -/

namespace Boundary
open Finset

variable {c : ℕ → ℕ → ℕ} {s a : Finset ℕ}

private theorem palette_compress (hg : Good c s) (hh : Hom c s a)
    {x : ℕ} (hx : x ∈ a) :
    (palette c s).card ≤ (palette c (insert x (s \ a))).card + (palette c a).card := by
  have hsub : palette c s ⊆ palette c (insert x (s \ a)) ∪ palette c a := by
    intro i hi
    obtain ⟨y, hy, z, hz, hn, he⟩ := mem_palette.mp hi
    have edge : ∀ w ∈ s, w ∉ a → w ∈ insert x (s \ a) :=
      fun w hw hw' => mem_insert_of_mem (mem_sdiff.mpr ⟨hw, hw'⟩)
    apply mem_union.mpr
    by_cases ya : y ∈ a
    · by_cases za : z ∈ a
      · exact Or.inr (mem_palette.mpr ⟨y, ya, z, za, hn, he⟩)
      · exact Or.inl (mem_palette.mpr ⟨x, mem_insert_self _ _, z, edge z hz za,
          fun h => za (h ▸ hx), (hh x hx y ya z hz za).trans he⟩)
    · by_cases za : z ∈ a
      · exact Or.inl (mem_palette.mpr ⟨x, mem_insert_self _ _, y, edge y hy ya,
          fun h => ya (h ▸ hx), (hh x hx z za y hy ya).trans ((hg.1 z hz y hy).trans he)⟩)
      · exact Or.inl (mem_palette.mpr ⟨y, edge y hy ya, z, edge z hz za, hn, he⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

private theorem countAndPlan (hg : Good c s) (hs : s.Nonempty) :
    (palette c s).card + 1 ≤ s.card ∧
    (s.card ≤ (palette c s).card + 2 →
      ∃ p, Plan c s p ∧ (palette c s).card + 1 + p ≤ s.card) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hp : PrimeBlock c s
    · have upper := prime_density hg hp hs
      have pos := card_pos.mpr hs
      refine ⟨by omega, fun hr => ?_⟩
      by_cases one : s.card = 1
      · obtain ⟨x, hx⟩ := card_eq_one.mp one
        exact ⟨0, hx.symm ▸ Plan.single x, by omega⟩
      by_cases two : s.card = 2
      · exact ⟨0, Plan.pair two, by omega⟩
      obtain ⟨h4, h2⟩ := primitive hg hp (by omega) hr
      exact ⟨1, Plan.four h4 hp h2, by omega⟩
    · unfold PrimeBlock at hp
      push_neg at hp
      obtain ⟨a, ha, h2, hh, hne⟩ := hp
      have na : a.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := na
      let b := insert x (s \ a)
      have hb : b ⊆ s := insert_subset_iff.mpr ⟨ha hx, sdiff_subset⟩
      have nb : b.Nonempty := ⟨x, mem_insert_self _ _⟩
      have counts : b.card + a.card = s.card + 1 := by
        dsimp [b]
        rw [card_insert_of_not_mem (not_mem_sdiff_of_mem_right hx)]
        have := card_sdiff_add_card_eq_card ha
        omega
      have asub : a ⊂ s := ⟨ha, fun h => hne (Subset.antisymm ha h)⟩
      have bsub : b ⊂ s := by
        refine ⟨hb, fun h => ?_⟩
        have := card_le_card h
        omega
      obtain ⟨ua, pa⟩ := ih a asub (hg.restrict ha) ⟨x, hx⟩
      obtain ⟨ub, pb⟩ := ih b bsub (hg.restrict hb) nb
      have bound : (palette c s).card ≤ (palette c b).card + (palette c a).card :=
        palette_compress hg hh hx
      refine ⟨by omega, fun hr => ?_⟩
      obtain ⟨p, out, cp⟩ := pb (by omega)
      obtain ⟨q, inside, cq⟩ := pa (by omega)
      exact ⟨p + q, Plan.splice ha hx hh out inside, by omega⟩

theorem color_bound (hg : Good c s) (hs : s.Nonempty) :
    (palette c s).card + 1 ≤ s.card :=
  (countAndPlan hg hs).1

theorem structural (hg : Good c s) (hs : s.Nonempty)
    (hr : s.card ≤ (palette c s).card + 2) :
    ∃ p, Plan c s p ∧ (palette c s).card + 1 + p ≤ s.card :=
  (countAndPlan hg hs).2 hr

end Boundary
