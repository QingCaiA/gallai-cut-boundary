import Boundary.Algorithm
import Boundary.Witness

namespace Boundary
open Finset

variable {n : ℕ}

/-- The largest palette admitting a separation is n-2, at every order ≥ 9. -/
theorem sharp_palette (hn : 9 ≤ n) :
    Gap n (n-2) ∧ ∀ j, Gap n j → j ≤ n-2 := by
  constructor
  · obtain ⟨s,c,sc,g,k,h,_⟩ := witnesses hn
    refine ⟨s,c,sc,g,by omega,?_⟩
    intro t d tn bd eq
    have tree := to_model bd
    rw [tn,eq] at tree
    exact h tree
  · rintro j ⟨s,c,sc,g,k,h⟩
    by_contra! hj
    exact h s c sc (full_palette g (card_pos.mp (by omega)) (by omega)) rfl

/-- A stronger separation: in every realization of the chosen distribution
even the first monochromatic cut is impossible. -/
theorem forced_robust (hn : 9 ≤ n) :
    ∃ (s : Finset ℕ) (c : ℕ → ℕ → ℕ), s.card = n ∧ Good c s ∧
      (palette c s).card + 2 = n ∧
      ∀ (t : Finset ℕ) (d : ℕ → ℕ → ℕ), t.card = n → Good d t → mass d t = mass c s →
        Plan d t 1 ∧ ¬ Plan d t 0 ∧
        ∀ a b : Finset ℕ, a.Nonempty → b.Nonempty → Disjoint a b → a ∪ b = t →
          ∀ i : ℕ, ¬ (∀ x ∈ a, ∀ y ∈ b, d x y = i) := by
  obtain ⟨s,c,sc,g,k,h,avoid⟩ := witnesses hn
  refine ⟨s,c,sc,g,k,?_⟩
  intro t d tn gd eq
  have same : palette d t = palette c s := by
    ext i
    rw [mem_iff_mass, mem_iff_mass, eq]
  have fail : ¬ Model t.card (mass d t) := by rwa [tn,eq]
  have hk : t.card ≤ (palette d t).card + 2 := by rw [same]; omega
  have plans := one_exception gd (card_pos.mp (by omega)) hk fail
  exact ⟨plans.2.1,plans.2.2,no_cut gd hk fail (by rw [tn,eq]; exact avoid)⟩

theorem boundary (hn : 0 < n) : CompleteAt n ↔ n ≤ 8 := by
  constructor
  · intro h
    by_contra! big
    obtain ⟨s,c,sc,g,_,fail⟩ := (sharp_palette (n := n) (by omega)).1
    obtain ⟨d,_,hd,eq⟩ := h s c sc g
    exact fail s d sc hd eq
  · intro small s c sc g
    exact realize (small_model g (card_pos.mp (by omega)) (by omega)) rfl

theorem threshold (hn : 0 < n) : Gap n (n-2) ↔ 9 ≤ n := by
  refine ⟨?_, fun h => (sharp_palette h).1⟩
  rintro ⟨s,c,sc,g,_,fail⟩
  by_contra! less
  obtain ⟨d,_,hd,eq⟩ := (boundary hn).mpr (by omega) s c sc g
  exact fail s d sc hd eq

theorem first_forces {s : Finset ℕ} {c : ℕ → ℕ → ℕ}
    (hs : s.card = 9) (hg : Good c s) (he : mass c s = nineMass) :
    ∀ a b : Finset ℕ, a.Nonempty → b.Nonempty → Disjoint a b → a ∪ b = s →
      ∀ i : ℕ, ¬ (∀ x ∈ a, ∀ y ∈ b, c x y = i) := by
  obtain ⟨_,k,eq,fail,av⟩ := first_witness
  have same : palette c s = palette atNine (range 9) := by
    ext i
    rw [mem_iff_mass,mem_iff_mass,he,eq]
  exact no_cut hg (by rw [same]; omega) (by rwa [hs,he]) (by rw [hs,he]; exact av)

/-- The direct converse question for each of the two exact-budget searches. -/
theorem algorithm_boundary (largest : Bool) (hn : 0 < n) :
    (∀ (s : Finset ℕ) (c : ℕ → ℕ → ℕ), s.card = n → Good c s →
      Run largest {n} (mass c s)) ↔ n ≤ 8 := by
  rw [← boundary hn]
  constructor
  · intro alg s c sc g
    exact realize ((schedule_iff largest).mp (alg s c sc g)) sc
  · intro h s c sc g
    obtain ⟨d,_,bd,eq⟩ := h s c sc g
    rw [← eq, ← sc]
    exact (schedule_iff largest).mpr (to_model bd)

theorem first_irreducible (largest : Bool) : ¬ Run largest {9} nineMass :=
  fun h => first_witness.2.2.2.1 ((schedule_iff largest).mp h)

end Boundary
