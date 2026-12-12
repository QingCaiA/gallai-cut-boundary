import Boundary.Model
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Compress a homogeneous set into one weighted vertex. Contributions
of edges internal to that set become the load at the new vertex. -/

namespace Boundary
open Finset

variable {c : ℕ → ℕ → ℕ} {s a : Finset ℕ} {x : ℕ}

private theorem splitSum (ha : a ⊆ s) (w : ℕ → ℕ) :
    (∑ z ∈ s, w z) = (∑ z ∈ a, w z) + ∑ z ∈ s \ a, w z := by
  rw [add_comm, ← sum_union sdiff_disjoint, sdiff_union_of_subset ha]

private theorem sumOutside (hx : x ∈ a) (w : ℕ → ℕ) (k : ℕ) :
    (∑ y ∈ insert x (s \ a), if y = x then k else w y) = k + ∑ y ∈ s \ a, w y := by
  rw [sum_insert (not_mem_sdiff_of_mem_right hx), if_pos rfl]
  congr 1
  refine sum_congr rfl ?_
  intro y hy
  exact if_neg fun h : y = x => (mem_sdiff.mp hy).2 (h.symm ▸ hx)

theorem sum_splice (ha : a ⊆ s) (hx : x ∈ a) (w : ℕ → ℕ) :
    (∑ z ∈ s, w z) = ∑ y ∈ insert x (s \ a), if y = x then ∑ z ∈ a, w z else w y := by
  rw [sumOutside hx w, splitSum ha w]

theorem load_splice (hg : Good c s) (ha : a ⊆ s) (hx : x ∈ a) (hh : Hom c s a)
    (w : ℕ → ℕ) (f : ℕ → ℕ → ℕ) :
    load c s w f = load c (insert x (s \ a))
      (fun y => if y = x then ∑ z ∈ a, w z else w y)
      (fun y => if y = x then load c a w f else f y) := by
  funext i
  let b := s \ a
  let W := fun y => if y = x then ∑ z ∈ a, w z else w y
  let E := fun (u : ℕ → ℕ) y z => if y ≠ z ∧ c y z = i then u y * u z else 0
  have xb : x ∉ b := not_mem_sdiff_of_mem_right hx
  have outside : ∀ y ∈ b, W y = w y := by
    intro y hy
    exact if_neg fun h : y = x => xb (h ▸ hy)
  have symm : ∀ (u : ℕ → ℕ), ∀ y ∈ s, ∀ z ∈ s, E u y z = E u z y := by
    intro u y hy z hz
    simp only [E, hg.1 y hy z hz, ne_comm (a := y) (b := z), Nat.mul_comm (u y)]
  -- The sum over a of the edges ending at y is a single weighted edge.
  have column : ∀ y ∈ b, (∑ z ∈ a, E w z y) = E W x y := by
    intro y hy
    have hxy : x ≠ y := fun h => xb (h.symm ▸ hy)
    obtain ⟨ys, ya⟩ := mem_sdiff.mp hy
    have wx : W x = ∑ z ∈ a, w z := if_pos rfl
    unfold E
    rw [wx, outside y hy, Finset.sum_mul]
    by_cases hc : c x y = i
    · rw [if_pos ⟨hxy, hc⟩]
      refine sum_congr rfl ?_
      intro z hz
      exact if_pos ⟨fun h => ya (h ▸ hz), (hh z hz x hx y ys ya).trans hc⟩
    · rw [if_neg fun h => hc h.2]
      refine sum_eq_zero ?_
      intro z hz
      exact if_neg fun h => hc ((hh x hx z hz y ys ya).trans h.2)
  have row : ∀ y ∈ b, (∑ z ∈ a, E w y z) = E W y x := by
    intro y hy
    have ys := (mem_sdiff.mp hy).1
    rw [symm W y ys x (ha hx), ← column y hy]
    exact sum_congr rfl fun z hz => symm w y ys z (ha hz)
  have inner : (∑ z ∈ a, ∑ y ∈ s, E w z y) =
      (∑ z ∈ a, ∑ y ∈ a, E w z y) + ∑ y ∈ insert x b, E W x y := by
    simp_rw [splitSum ha (E w _)]
    rw [sum_add_distrib, sum_insert xb, show E W x x = 0 from if_neg (by simp), zero_add]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl column
  have outer : (∑ y ∈ b, ∑ z ∈ s, E w y z) =
      ∑ y ∈ b, ∑ z ∈ insert x b, E W y z := by
    refine sum_congr rfl ?_
    intro y hy
    rw [splitSum ha (E w y), row y hy, sum_insert xb]
    congr 1
    refine sum_congr rfl ?_
    intro z hz
    simp only [E, outside y hy, outside z hz]
  have vertex : (∑ y ∈ insert x b, (if y = x then load c a w f else f y) i) =
      load c a w f i + ∑ y ∈ b, f y i := by
    simp only [ite_apply]
    exact sumOutside hx (fun y => f y i) _
  change (∑ y ∈ s, f y i) + (∑ y ∈ s, ∑ z ∈ s, E w y z) =
    (∑ y ∈ insert x b, (if y = x then load c a w f else f y) i) +
    (∑ y ∈ insert x b, ∑ z ∈ insert x b, E W y z)
  rw [vertex, splitSum ha (fun y => f y i), splitSum ha (fun y => ∑ z ∈ s, E w y z),
    inner, outer, sum_insert (f := fun y => ∑ z ∈ insert x b, E W y z) xb]
  change _ = ((∑ y ∈ a, f y i) + (∑ y ∈ a, ∑ z ∈ a, E w y z) + ∑ y ∈ b, f y i) + _
  dsimp only [b]
  ac_rfl

end Boundary
