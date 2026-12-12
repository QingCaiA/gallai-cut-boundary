import Boundary.Binary
import Boundary.Profile

/-! Count the two selected colours with multiplicity in a binary cut tree.
Each remaining colour occupies at least one other cut. -/
namespace Boundary
open Finset

variable {c : ℕ → ℕ → ℕ} {s a b : Finset ℕ} {i m : ℕ}

private theorem positiveSum (s : Finset ℕ) (f : ℕ → ℕ) :
    0 < ∑ x ∈ s, f x ↔ ∃ x ∈ s, 0 < f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, Nat.add_pos_iff_pos_or_pos, ih]
    simp

theorem mem_iff_mass : i ∈ palette c s ↔ 0 < mass c s i := by
  have eq (p : Prop) [Decidable p] : (0 < if p then 1 else 0) ↔ p := by
    split <;> simp_all
  simp only [mem_palette, mass, positiveSum, eq]

private noncomputable def score (i j : ℕ) : ℕ := if i = j then 1 else 0

private theorem crossMass (hd : Disjoint a b) (hc : ∀ x ∈ a, ∀ y ∈ b, c x y = i)
    (j : ℕ) :
    (∑ x ∈ a, ∑ y ∈ b, if x ≠ y ∧ c x y = j then 1 else 0) =
      a.card * (b.card * score i j) := by
  apply sum_const_nat
  intro x hx
  apply sum_const_nat
  intro y hy
  have h : x ≠ y := fun h => disjoint_left.mp hd hx (h.symm ▸ hy)
  simp [h, hc x hx y hy, score]

private theorem massJoin (hd : Disjoint a b)
    (hc : ∀ x ∈ a, ∀ y ∈ b, c x y = i ∧ c y x = i) (j : ℕ) :
    mass c (a ∪ b) j = mass c a j + mass c b j + score i j * (2 * (a.card * b.card)) := by
  simp only [mass, sum_union hd, sum_add_distrib]
  rw [crossMass (c := c) (i := i) hd (fun x hx y hy => (hc x hx y hy).1) j,
    crossMass (c := c) (i := i) hd.symm (fun y hy x hx => (hc x hx y hy).2) j]
  ring

/-- Directed masses after adding a monochromatic cut. -/
theorem mass_union (hd : Disjoint a b)
    (hc : ∀ x ∈ a, ∀ y ∈ b, c x y = i ∧ c y x = i) (j : ℕ) :
    mass c (a ∪ b) j = mass c a j + mass c b j + if i = j then 2*(a.card*b.card) else 0 := by
  rw [massJoin hd hc]
  by_cases h : i = j <;> simp [score, h]

private noncomputable def rest (c : ℕ → ℕ → ℕ) (s : Finset ℕ) : Finset ℕ :=
  palette c s \ {0, 1}

private theorem memRest : i ∈ rest c s ↔ 0 < mass c s i ∧ 2 ≤ i := by
  simp only [rest, mem_sdiff, mem_insert, mem_singleton, mem_iff_mass]
  omega

private theorem countRest (hd : Disjoint a b)
    (hc : ∀ x ∈ a, ∀ y ∈ b, c x y = i ∧ c y x = i) :
    (rest c (a ∪ b)).card + score i 0 + score i 1 ≤
      (rest c a).card + (rest c b).card + 1 := by
  have sub : rest c (a ∪ b) ⊆ (rest c a ∪ rest c b) ∪ ({i} \ {0,1}) := by
    intro j hj
    simp only [memRest, massJoin hd hc, mem_union, mem_sdiff, mem_insert,
      mem_singleton, score] at hj ⊢
    by_cases h : i = j
    · exact Or.inr ⟨h.symm, by omega⟩
    · simp only [h, if_false, zero_mul] at hj
      omega
  have h := (card_le_card sub).trans (card_union_le _ _)
  have hu := card_union_le (rest c a) (rest c b)
  have weight : (({i} : Finset ℕ) \ {0,1}).card + score i 0 + score i 1 ≤ 1 := by
    by_cases h0 : i = 0
    · subst i
      simp [score]
    by_cases h1 : i = 1
    · subst i
      simp [score]
    simp [score, h0, h1]
    exact (card_le_card sdiff_subset).trans (card_singleton i).le
  omega

private theorem countTree (ht : Binary c s) (hm : 0 < m)
    (hsmall : ∀ i, 2 ≤ i → mass c s i ≤ 2*(m-1)) :
    ∃ p q : ℕ, Profile m s.card (mass c s 0) (mass c s 1) p q ∧
      p + q + (rest c s).card + 1 ≤ s.card := by
  induction ht with
  | single x =>
    refine ⟨0, 0, ?_, ?_⟩
    · simpa [mass] using (Profile.leaf (m := m))
    · simp [rest, palette]
  | @join a b i hd hc left right il ir =>
    obtain ⟨p,q,hp,hl⟩ := il (by
      intro j hj
      have h := hsmall j hj
      rw [massJoin hd hc] at h
      omega)
    obtain ⟨u,v,hu,hr⟩ := ir (by
      intro j hj
      have h := hsmall j hj
      rw [massJoin hd hc] at h
      omega)
    refine ⟨p+u+score i 0, q+v+score i 1, ?_, ?_⟩
    · rw [card_union_of_disjoint hd, massJoin hd hc, massJoin hd hc]
      refine Profile.join _ _ ?_ ?_ hp hu
      · unfold score
        split_ifs <;> omega
      · intro h
        have hi : 2 ≤ i := by
          unfold score at h
          split_ifs at h <;> omega
        have hcap := hsmall i hi
        rw [massJoin hd hc, score, if_pos rfl, one_mul] at hcap
        have ha : 0 < a.card := card_pos.mpr left.nonempty
        have hb : 0 < b.card := card_pos.mpr right.nonempty
        have hmul : a.card + b.card ≤ a.card * b.card + 1 := by
          nlinarith
        omega
    · rw [card_union_of_disjoint hd]
      have h := countRest hd hc
      omega

/-- The selected multiplicities together with the number of distinct
colours fit in the cut budget, counting the two selected colours once more. -/
theorem extract (ht : Binary c s) (hm : 0 < m)
    (hsmall : ∀ i, 2 ≤ i → mass c s i ≤ 2*(m-1)) :
    ∃ p q : ℕ, Profile m s.card (mass c s 0) (mass c s 1) p q ∧
      p + q + (palette c s).card ≤ s.card + 1 := by
  obtain ⟨p,q,hp,h⟩ := countTree ht hm hsmall
  refine ⟨p,q,hp,?_⟩
  unfold rest at h
  have hc := le_card_sdiff ({0,1} : Finset ℕ) (palette c s)
  have htwo : ({0,1} : Finset ℕ).card = 2 := by decide
  omega

end Boundary
